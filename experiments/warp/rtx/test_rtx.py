"""No provider requests or GPU. Use the pinned dependencies from rent.py."""

import json
import os
import tempfile
import unittest
from collections import Counter
from decimal import Decimal
from pathlib import Path
from struct import unpack_from
from unittest.mock import patch

from fixtures import expected, inputs, reference, verify
from link import digest, typed
from rent import claim, guard, quote
from report import audit, chains
from sequence import chain_inputs, chain_reference
from window import LIMIT, METHODS, MODES, ROUNDS, WINDOWS, Window


class Contracts(unittest.TestCase):
    def test_chain(self):
        data = Path(__file__).with_name("chain.jsonl").read_bytes()
        self.assertEqual(
            digest(data),
            "089aef5fb51d10fbe33ae4e9d1bb0c5d6b574583724a81591b80e5dfc27184bf",
        )
        header, *rows = map(json.loads, data.splitlines())
        results = chains(header, rows)
        self.assertEqual(results["joined"]["launches"], 4096)
        self.assertEqual(results["separate"]["launches"], 65536)
        for broken in (rows[:-1], rows[::-1], [{**rows[0], "launches": 16}, *rows[1:]]):
            with self.assertRaises(ValueError):
                chains(header, broken)
        with tempfile.TemporaryDirectory(dir=os.environ["JCODE_SCRATCH_DIR"]) as path:
            result = chain_reference(reference(Path(path)), chain_inputs())
        self.assertEqual(result, header["verified"]["chain"])
        self.assertEqual(result["history"][5], {"0": 992, "6": 32})
        self.assertEqual(result["history"][6], {"0": 1024})
        self.assertEqual(result["history"][8], {"0": 992, "11": 32})
        self.assertEqual(result["history"][9], {"0": 960, "11": 32, "7": 32})
        self.assertEqual(result["history"][-1], {"0": 992, "11": 32})
        self.assertEqual(
            result["output"],
            "53726653a8e3ab957160c7f2d31dcb20be88433aef62cd8b6b67a0180b936f7c",
        )

    def test_matrix(self):
        data = Path(__file__).with_name("matrix.jsonl").read_bytes()
        self.assertEqual(
            digest(data),
            "121fa9eac131fd2eee887fdd5cfba612c8599122f52ecf9d3a81f61160ca9eed",
        )
        header, *rows = map(json.loads, data.splitlines())
        self.assertEqual(sum(map(len, audit(header, rows).values())), 384)
        for broken in (rows[:-1], rows[::-1], [{**rows[0], "device_ns": 0}, *rows[1:]]):
            with self.assertRaises(ValueError):
                audit(header, broken)
        with tempfile.TemporaryDirectory(dir=os.environ["JCODE_SCRATCH_DIR"]) as path:
            cmd = reference(Path(path))
            for w in WINDOWS:
                recorded = header["verified"][w.name]
                self.assertEqual(
                    verify(cmd, w, inputs(w), recorded["output"]), recorded
                )

    def test_budget(self):
        rates = {
            "gpu_hour_cost_rtx6000": "3.39",
            "cpu_hour_cost": "0.0473",
            "mem_gib_hour_cost": "0.008",
            "egress_gib_cost": "0.04",
        }
        plan = quote(rates)
        self.assertEqual(plan["gpu"], "RTX-PRO-6000")
        self.assertAlmostEqual(float(plan["estimate_usd"]), 0.24746922)
        guard(plan, Decimal("0.25"))
        for ceiling in ["0.24", "NaN", "0", "Infinity", "0.31"]:
            with self.assertRaises(ValueError):
                guard(plan, Decimal(ceiling))
        for k in rates:
            with self.assertRaises(ValueError):
                quote({**rates, k: "NaN"})
        with tempfile.TemporaryDirectory(dir=os.environ["JCODE_SCRATCH_DIR"]) as path:
            root = Path(path)
            for i in range(4):
                self.assertEqual(claim(root).name, f"attempt-{i + 1}")
            with self.assertRaises(ValueError):
                claim(root)

    def test_launch_sizes(self):
        for bad in [
            (0, 1, 1),
            (1025, 1, 1),
            (1, 9, 1),
            (1, 1, 262145),
            (1024, 8, 262144),
        ]:
            with self.assertRaises(ValueError):
                Window("bad", *bad)
        for w in WINDOWS:
            self.assertEqual(w.output % 16, 0)
            self.assertLess(w.output, 1 << 31)
            for method in METHODS:
                policy, chunk, groups = w.geometry(method)
                self.assertLessEqual(groups, w.geometry("tile1k")[2])
                self.assertEqual(groups % w.slots, 0)
                self.assertEqual(
                    sum(
                        min(chunk, w.width - i * chunk)
                        for i in range(groups // w.slots)
                    ),
                    w.width,
                )
                if not policy:
                    self.assertEqual(groups, w.slots)
            if not w.stress:
                for mode in MODES:
                    slots = [m for r, which, m in w.order() if which == mode and r]
                    for i in range(4):
                        self.assertEqual(
                            Counter(slots[i::4]), dict.fromkeys(METHODS, ROUNDS // 4)
                        )

    def test_unchecked_body(self):
        for name in ("Gate", "Vote"):
            with self.assertRaises(ValueError):
                typed(name, b"return 0;")

    def test_tenant_boundaries(self):
        w = WINDOWS[0]
        raw = inputs(w)
        with tempfile.TemporaryDirectory(dir=os.environ["JCODE_SCRATCH_DIR"]) as path:
            cmd = reference(Path(path))
            actual, counts = expected(w, raw, cmd)
            self.assertEqual(counts["0"], 97)
            for slot, reason in [
                (0, 13),
                (2, 11),
                (3, 12),
                (8, 6),
                (9, 7),
                (10, 8),
                (11, 9),
                (14, 1),
                (15, 4),
                (16, 2),
                (17, 0),
                (15 + w.tenants, 0),
            ]:
                _, index, code, size = unpack_from(
                    "<4I", actual, 16 * (w.tenants + slot)
                )
                self.assertEqual(
                    (index, code, size), (slot, reason, 0 if reason else w.stride - 128)
                )
                start = w.header + slot * w.stride + 64
                if reason:
                    self.assertEqual(
                        actual[start : start + w.stride - 128], bytes(w.stride - 128)
                    )
            self.assertEqual(unpack_from("<I", actual, 4 * 16 + 4)[0], LIMIT)
            for slot in range(w.slots):
                pos = w.outbox + 16 * (w.tenants + slot)
                self.assertNotEqual(unpack_from("<I", actual, pos + 8)[0], 0)
                self.assertEqual(unpack_from("<I", actual, pos + 12)[0], 0)
            # Force differences in state, receipt, erased output and final guard.
            with patch("fixtures.expected", return_value=(bytes(actual), counts)):
                self.assertEqual(
                    verify(cmd, w, raw, digest(actual))["outcomes"], counts
                )
                for offset in (0, 16 * w.tenants, w.header + 64, len(actual) - 1):
                    actual[offset] ^= 1
                    with self.assertRaises(ValueError):
                        verify(cmd, w, raw, digest(actual))
                    actual[offset] ^= 1


if __name__ == "__main__":
    unittest.main()
