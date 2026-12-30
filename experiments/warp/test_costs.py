# /// script
# requires-python = ">=3.11"
# dependencies = ["modal==1.6.2", "numpy==2.5.5"]
# ///
"""Offline cost and preflight checks. No accounts, networks or rented workers."""

import io
import unittest
from contextlib import redirect_stderr, redirect_stdout
from copy import deepcopy
from decimal import Decimal
from unittest.mock import Mock, patch

import c8a
import cloud
import economics

RATES = {
    "cpu_hour_cost": "0.04730",
    "mem_gib_hour_cost": "0.00800",
    "gpu_hour_cost_rtx6000": "3.03",
    "gpu_hour_cost_h200": "4.54",
    "gpu_hour_cost_l4": "0.80",
}


class Preflight(unittest.TestCase):
    def test_quote(self):
        plan = cloud.quote(RATES, list(cloud.TARGETS))
        self.assertEqual(cloud.estimate(plan, 180), Decimal("0.48093"))
        self.assertEqual(plan["RTX-PRO-6000"]["hourly_usd"], 3.1726)
        for targets in ([], ["L4", "L4"]):
            with self.assertRaises(ValueError):
                cloud.quote(RATES, targets)
        for value in ("0", "NaN", "-1", "Infinity"):
            with self.assertRaises(ValueError):
                cloud.quote({**RATES, "cpu_hour_cost": value}, ["CPU"])

    def test_no_launch(self):
        app, fn = Mock(), Mock()
        with (
            patch.object(cloud.modal.Workspace, "from_context") as ws,
            patch.object(cloud, "prepare", return_value=(app, fn)),
            patch("build.resident_inputs", return_value=()) as build,
            redirect_stdout(io.StringIO()),
            redirect_stderr(io.StringIO()),
        ):
            rates = ws.return_value.billing.rates
            rates.return_value = RATES
            with patch("sys.argv", ["cloud.py"]):
                cloud.main()
            for flags in (
                ["--run"],
                ["--max-estimate-usd", "1"],
                ["--run", "--max-estimate-usd", "NaN"],
                ["--run", "--max-estimate-usd", "0.1"],
            ):
                with (
                    self.assertRaises(SystemExit),
                    patch("sys.argv", ["cloud.py", *flags]),
                ):
                    cloud.main()
            build.assert_not_called()
            rates.side_effect = (RATES, {**RATES, "gpu_hour_cost_l4": "0.81"})
            with (
                self.assertRaises(SystemExit),
                patch("sys.argv", ["cloud.py", "--run", "--max-estimate-usd", "1"]),
            ):
                cloud.main()
            build.assert_called_once()
            app.run.assert_not_called()
            fn.remote.assert_not_called()


class Economics(unittest.TestCase):
    def setUp(self):
        self.row = {
            "engine": "cpu",
            "case": "mixed",
            "actors": 100,
            "hot": {"completed": 10},
            "cold": {"completed": 5},
            "selected": {"completed": 0},
            "input_sha256": "fixture",
            "wall_ns": {
                "hot_once": [1000, 9000],
                "hot_simd": [4000, 4000],
                "cold_once": [500, 500],
                "cold_tickets_emit": [3000, 3000],
                "warp_wake_pct_run": [1, 1],
                "warp_wake_one": [50] * 31,
            },
        }
        self.report = {"identity": "same", "rounds": 2, "results": [self.row]}

    def test_sustained_and_priced(self):
        self.assertTrue(
            all(
                r["usd_per_billion"] is None for r in economics.summarize([self.report])
            )
        )
        self.report["plan"] = {"hourly_usd": 3.60}
        tiers = {r["contract"]: r for r in economics.summarize([self.report])}
        self.assertEqual(tiers["hot"]["mode"], "hot_simd")
        self.assertEqual(tiers["hot"]["per_second"], 2_500_000)
        self.assertAlmostEqual(tiers["hot"]["usd_per_billion"], 0.4)
        self.assertEqual(tiers["compact"]["completed_per_batch"], 5)
        self.assertAlmostEqual(tiers["visible"]["usd_per_billion"], 0.6)
        self.assertEqual(tiers["restore_one"]["completed_per_batch"], 1)
        self.assertNotIn("visible_1pct", tiers)

    def test_incompatible(self):
        other = deepcopy(self.report)
        other["results"][0]["input_sha256"] = "unrelated"
        with self.assertRaises(ValueError):
            economics.summarize([self.report, other])
        self.row["wall_ns"]["hot_once"] = [1234]
        with self.assertRaises(ValueError):
            economics.summarize([self.report])

    def test_wake_contracts(self):
        self.row["selected"] = {"completed": 3, "ids_sha256": "set-a"}
        self.row["wall_ns"] = {
            "t1_warp_wake_pct": [1, 1],  # restore only, no replies
            "t1_warp_eight_wake_pct_run": [500, 600],
            "t4_cold_pct_emit": [400, 400],
            "fused_wake_pct_run": [350, 600],
            "fused_restore_run": [3000, 3000],
            "suspend_fused": [5000, 5000],
        }
        tiers = {r["contract"]: r for r in economics.summarize([self.report])}
        self.assertEqual(tiers["visible_1pct"]["mode"], "t4_cold_pct_emit")
        self.assertEqual(tiers["visible_1pct"]["completed_per_batch"], 3)
        self.assertEqual(tiers["visible"]["completed_per_batch"], 5)
        self.assertEqual(tiers["suspend"]["completed_per_batch"], 10)
        other = deepcopy(self.report)
        other["results"][0]["selected"]["ids_sha256"] = "set-b"
        with self.assertRaises(ValueError):
            economics.summarize([self.report, other])

    def test_team_identity(self):
        self.report["devices"] = {"cpu": {"threads": 16, "processor": "A"}}
        for mismatch in ({"threads": 1}, {"processor": "B"}):
            other = deepcopy(self.report)
            other["devices"]["cpu"].update(mismatch)
            with self.assertRaises(ValueError):
                economics.summarize([self.report, other])

    def test_padded_cuda_name(self):
        self.row["engine"] = "cuda"
        self.report["devices"] = {"cuda": {"processor": "NVIDIA L4\0\0    "}}
        other = deepcopy(self.report)
        other["devices"]["cuda"]["processor"] = "NVIDIA L4"
        self.assertTrue(economics.holdout([self.report, other]))
        other["devices"]["cuda"]["processor"] = "NVIDIA H200"
        with self.assertRaises(ValueError):
            economics.holdout([self.report, other])

    def test_holdout(self):
        other = deepcopy(self.report)
        times = other["results"][0]["wall_ns"]
        times.update(hot_once=[10, 10], hot_simd=[20000, 20000])
        result = economics.holdout([self.report, other])
        hot = next(r for r in result if r["contract"] == "hot")
        self.assertEqual(hot["mode"], "hot_simd")
        self.assertEqual(hot["trials"], 2)
        self.assertEqual(hot["per_second"], 500_000)
        with self.assertRaises(ValueError):
            economics.holdout([self.report])
        del times["hot_simd"]
        with self.assertRaises(ValueError):
            economics.holdout([self.report, other])

    def test_split_trials(self):
        self.report.update(target="CPU", rounds=11, plan={"hourly_usd": 3.6})
        self.row["wall_ns"] = {
            "hot_once": [1000] * 5 + [8000] * 6,
            "hot_simd": [2000] * 5 + [1000] * 6,
            "warp_wake_one": [100] * 15 + [500] * 16,
        }
        gpu = deepcopy(self.report)
        gpu.update(target="L4", plan={"hourly_usd": 7.2})
        gpu["results"][0]["engine"] = "cuda"
        rows = {
            (r["target"], r["contract"]): r
            for r in economics.split_trials([self.report, gpu])
        }
        hot = rows["CPU", "hot"]
        self.assertEqual((hot["mode"], hot["trials"]), ("hot_once", 6))
        self.assertAlmostEqual(hot["usd_per_billion"], 0.8)
        self.assertAlmostEqual(rows["L4", "hot"]["usd_per_billion"], 1.6)
        self.assertEqual(rows["L4", "restore_one"]["trials"], 16)
        self.assertEqual(rows["CPU", "restore_one"]["median_us"], 0.5)
        with self.assertRaises(ValueError):
            economics.split_trials([self.report, self.report])

    def test_guest_holdout_selects_team_before_scoring(self):
        self.report.update(numpy="same", plan={"hourly_usd": 5.0})
        self.report["devices"] = {"cpu": {"threads": 48}}
        self.report["target"] = "C8a-t48"
        self.row["wall_ns"] = {"hot_once": [1000, 6000]}
        large = deepcopy(self.report)
        large["target"] = "C8a-t96"
        large["devices"]["cpu"]["threads"] = 96
        large["results"][0]["wall_ns"] = {"hot_once": [2000, 1500]}
        gpu = deepcopy(self.report)
        gpu.update(target=c8a.RTX, plan={"hourly_usd": 2.5})
        gpu["results"][0].update(engine="cuda", wall_ns={"hot_once": [1000, 2000]})
        reports = [self.report, large, gpu]
        (full,) = c8a.compare(reports)
        (test,) = c8a.compare(reports, split=True)
        self.assertEqual(full[2]["mode"], "t96:hot_once")
        self.assertEqual(test[2]["mode"], "t48:hot_once")
        self.assertAlmostEqual(test[4], 6)
        self.assertAlmostEqual(test[5], 15 / c8a.QUOTE)
        large["plan"]["hourly_usd"] = 10.0
        with self.assertRaises(ValueError):
            list(c8a.compare(reports))


if __name__ == "__main__":
    unittest.main()
