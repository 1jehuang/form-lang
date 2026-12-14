import json
import tempfile
import unittest
from collections import Counter
from unittest.mock import patch
from report import capacity_report
from pathlib import Path

from report import check_stagger, check_frontier, check_alphabet, check_trial, SURFACES, account, gap_row, read_trace, timings, verify


class ResourceTest(unittest.TestCase):
    @patch('report.subprocess.check_output')
    def test_capacity_cuts(self, run):
        ops = Counter(vpand=1, vpandn=1, vpor=1, vpxor=2, jne=3)
        run.return_value = '1 2 2 2 3 3\n'
        rows = list(capacity_report(ops, 192, 128))
        self.assertEqual(run.call_args.args[0][-5:],
                         ['8:8', '5:4', '192:96', '128:64', '320:128'])
        self.assertIn('Joint floor: 3 cycles', '\n'.join(rows))
        run.return_value = '1 2 2 2 3 10\n'
        with self.assertRaises(ValueError):
            list(capacity_report(ops, 192, 128))

    def test_staggered_ties(self):
        before={f"{kind}_{stage}":(0,0) for kind in ('lev','pair','triple','quad')
                for stage in ('first_last','short32','short16')}
        before.update({f'stagger_{w}_p{p}':(0,0) for w in (16,32,64) for p in range(1,5)})
        before['lev_short32']=(4,45)
        after=dict(before,lev_short32=(0,0))
        # Lengths 10,10,12,13. The triple phase has no iterations.
        for phase, steps in enumerate([1,2,0,10],1):
            after[f'stagger_32_p{phase}']=(1,steps)
        check_stagger(before,after)
        self.assertEqual(account(after)['steps'],45)
        self.assertEqual(account(after)['calls'],1)
        with self.assertRaises(ValueError):
            check_stagger(before,dict(after,stagger_32_p3=(1,1)))

    def test_frontier(self):
        check_frontier({"windows_next": (6, 90)}, {"windows_next": (6, 80)})
        for wrong in [{}, {"windows_next": (7, 80)}, {"windows_next": (6, 91)}]:
            with self.assertRaises(ValueError):
                check_frontier({"windows_next": (6, 90)}, wrong)
        with self.assertRaises(ValueError):
            check_frontier({"lev_first": (1, 90)}, {"lev_first": (1, 80)})

    def test_block_accounting(self):
        # Two external boundaries per text, three internal in each fused call.
        totals = account(
            {
                "quad_first": (1, 17),
                "quad_next": (1, 17),
                "quad_next_last": (1, 17),
                "fused4": (2, 30),
                "pair_short16": (1, 5),
            }
        )
        self.assertEqual(totals["steps"], 4 * 3 * 17 + 4 * 30 + 2 * 5)
        self.assertEqual(totals["register"], 90)
        self.assertEqual(totals["handoffs"], 136 + 90)
        self.assertEqual(totals["joint"], totals["steps"] + totals["handoffs"])
        with self.assertRaises(ValueError):
            account({"lev_first": (1, 65)})

    def test_corridor_is_not_a_full_sweep(self):
        trace = {"windows_first": (3, 1320), "windows_next_last": (3, 1275)}
        with self.assertRaises(ValueError):
            account(trace)
        got = account(trace, clipped=True)
        self.assertNotIn("joint", got)
        self.assertNotIn("handoffs", got)
        self.assertEqual(got["steps"], 3 * (1320 + 1275))

    def test_window_bound(self):
        metrics = account(
            {
                "windows_first": (3, 2250),
                "windows_next": (30, 22500),
                "windows_next_last": (3, 2250),
            }
        )
        self.assertEqual(metrics["windows"], 81000)
        self.assertEqual(metrics["handoffs"], 74250)
        verify(
            [750] * 9,
            {
                "steps": (81000 * 256, 81000, 0, 81000),
                "handoffs": (74250 * 4, 74250, 0, 74250),
                "joint": (155250 * 256, 155250, 0, 155250),
            },
            metrics,
        )

    def test_trial_accounting(self):
        full = {"windows_first": (3, 2250), "windows_next": (30, 22500),
                "windows_next_last": (3, 2250)}
        replay = {"windows_first": (4, 1600), "windows_next": (40, 23000),
                  "windows_next_last": (4, 1600)}
        check_trial(full, replay, 750)
        for bad in [(3, 1600), (5, 1600), (4, 3001)]:
            with self.assertRaises(ValueError):
                check_trial(full, dict(replay, windows_first=bad), 750)

    def test_alphabet_trace(self):
        before={"quad_short16": (2,1500), "quad_first": (2,1500)}
        check_alphabet(before,dict(before,quad_short16=(0,0)),750)
        for bad in [dict(before,quad_short16=(1,749)),dict(before,quad_first=(0,0)),{}]:
            with self.assertRaises(ValueError):
                check_alphabet(before,bad,750)

    def test_directions(self):
        # Pattern 65 costs 128 * 128, reversed costs 128 * 65.
        # For 64 vs 65, changing direction can instead introduce a carry.
        lengths = [64, 65, 128]
        fixed = 64 * 65 + 64 * 128 + 128 * 128
        free = 64 * 65 + 64 * 128 + 128 * 65
        limits = {
            "steps": (free, (free + 255) // 256, 0, (fixed + 255) // 256),
            "handoffs": (65, 17, 0, 32),
            "joint": (
                free + 64 * 65,
                (free + 64 * 65 + 255) // 256,
                0,
                (fixed + 64 * 128 + 255) // 256,
            ),
        }
        actual = {k: v[3] for k, v in limits.items()}
        for k, (units, low, _, f) in limits.items():
            limits[k] = (units, low, f - low, f)
        verify(lengths, limits, actual)
        actual["steps"] -= 1
        with self.assertRaises(ValueError):
            verify(lengths, limits, actual)

    def test_empty_and_invalid(self):
        self.assertIn("n/a", gap_row("no work", 0, 0))
        with self.assertRaises(ValueError):
            gap_row("bad", 0, 1)
        text = "2 1 0\n" + "".join(f"surface {s}\nlev_next 1 64\n" for s in SURFACES)
        self.assertEqual(read_trace(text)[1], {"lev_next": (1, 64)})
        with self.assertRaises(ValueError):
            read_trace(text.replace("1 64", "1 65", 1))

    def test_reject_mixed_evidence(self):
        with tempfile.TemporaryDirectory() as d:
            log = Path(d) / "log"
            rows = [
                {
                    "name": f"{s} AVX2 Myers",
                    "protocol": "native",
                    "input_sha256": "abc",
                    "run": "id",
                    "n": 33,
                    "validation": "pairwise DP",
                    "cpu": "cpu",
                    "affinity": "1",
                    "commit": "commit",
                }
                for s in SURFACES
            ]
            log.write_text("".join(json.dumps(r) + "\n" for r in rows))
            self.assertEqual(len(timings(log, "id", "abc")), 3)
            with self.assertRaises(ValueError):
                timings(log, "id", "wrong")
            rows[0]["affinity"] = "2"
            log.write_text("".join(json.dumps(r) + "\n" for r in rows))
            with self.assertRaises(ValueError):
                timings(log, "id", "abc")


if __name__ == "__main__":
    unittest.main()
