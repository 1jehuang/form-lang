"""Receipt regressions. No device, publication, Python packages or build needed."""

import io
import unittest
from collections import Counter, defaultdict
from contextlib import redirect_stdout

import report


class Receipts(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rows = list(report.load(report.SAMPLES))

    def test_complete_runs(self):
        blocking = report.SAMPLES.with_name("arc-blocking-2026-12-31.jsonl")
        for rows, rate, wins, sensitivity in (
            (self.rows, "136.56", "0/6", "93.36%"),
            (list(report.load(blocking)), "129.18", "1/6", "96.72%"),
        ):
            with self.subTest(rate=rate):
                groups = report.audit(rows)
                self.assertEqual(len(rows), 339)
                self.assertEqual(sum(r["trial"] == 0 for r in rows), 45)
                self.assertEqual(len(groups), 45)
                for mode in ("stream", "reset", "kvm", "direct"):
                    counts = Counter()
                    for (jobs, slots, posts, path), samples in groups.items():
                        if path == mode:
                            counts[jobs] += slots * posts * len(samples)
                    self.assertEqual(
                        counts,
                        {1: 8, 256: 8, 1024: 8}
                        if mode == "direct"
                        else {1: 1112, 256: 362, 1024: 32},
                    )
                output = io.StringIO()
                with redirect_stdout(output):
                    report.summarize(groups)
                lines = output.getvalue().splitlines()
                self.assertIn("0/14 rates", lines[-2])
                self.assertTrue(lines[-2].endswith(sensitivity))
                self.assertEqual(
                    lines[-1],
                    "Measured: 294 windows, 4542 batches, 389904 objects, 5888311296 ELF bytes",
                )
                # Count / total time, not count / median or mean of rates.
                case = next(
                    line.split()
                    for line in lines
                    if line.split()[:4] == ["1", "4", "32", "stream"]
                )
                self.assertEqual((case[5], case[-1]), (rate, wins))

    def test_balanced_rotation(self):
        # Independent of group.schedule(): each path occupies each position
        # twice per configuration. Never count a warmup toward that balance.
        trials = defaultdict(list)
        for r in self.rows:
            trials[r["jobs"], r["parallel"], r["posts"], r["trial"]].append(r["path"])
        positions = Counter()
        for (jobs, slots, posts, trial), order in trials.items():
            paths = {"stream", "kvm", "reset"}
            if slots == posts == 1:
                paths.add("direct")
            self.assertCountEqual(order, paths)
            if trial:
                for i, mode in enumerate(order):
                    positions[jobs, slots, posts, mode, i] += 1
        self.assertEqual(len(positions), 11 * 3**2 + 3 * 4**2)
        self.assertEqual(set(positions.values()), {2})

    def test_sequence(self):
        rows = self.rows
        for bad in (
            rows[1:],
            rows[:-1],
            rows + rows[:1],
            rows[:4] + rows[5:6] + rows[4:5] + rows[6:],
            rows[:4] + rows[5:6] + rows[5:],
        ):
            with self.assertRaises(ValueError):
                report.audit(bad)

    def reject(self, index, **changes):
        rows = self.rows.copy()
        rows[index] = {**rows[index], **changes}
        with self.subTest(index=index, changes=changes), self.assertRaises(ValueError):
            report.audit(rows)

    def test_fields(self):
        with self.assertRaisesRegex(ValueError, "duplicate"):
            report.unique_fields([("wall_ms", 1), ("wall_ms", 2)])
        with self.assertRaisesRegex(ValueError, "fields"):
            report.audit([{}])
        self.reject(0, jobs=True)
        self.reject(0, trial=0.0)
        self.reject(1, ticks=100)
        self.reject(1, compiler_ms=1)
        self.reject(2, check_ms=[1])
        self.reject(3, check_ms=False)

    def test_clocks(self):
        self.reject(0, cpu_ms=float("nan"))
        self.reject(0, check_ms=0)
        self.reject(0, compiler_ms=[float("inf")])
        self.reject(0, compiler_ms=[-1])
        self.reject(0, compiler_ms=[])
        self.reject(0, os_ms=[1, 2])
        self.reject(0, os_ms=[1, self.rows[0]["post_ms"] + 1, 1])
        self.reject(0, open_ms=self.rows[0]["open_ms"] + 1)
        self.reject(0, check_ms=self.rows[0]["collect_ms"] + 1)
        self.reject(1, kvm_ms=self.rows[1]["wall_ms"])
        self.reject(3, gates_ms=self.rows[3]["wall_ms"])

    def test_control(self):
        self.reject(0, restore_ms=1)
        self.reject(2, template_ms=0)
        self.reject(2, template_ms=self.rows[2]["template_ms"] + 1)
        self.reject(2, restore_ms=0)
        self.reject(0, turns=3)
        self.reject(0, syscalls=3)
        self.reject(0, ticks=2097153)
        self.reject(3, ticks=self.rows[3]["ticks"] + 1)


if __name__ == "__main__":
    unittest.main()
