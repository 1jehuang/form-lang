"""Check the continuation cut against the real linked FIP, without a render device."""

import os
import unittest
from dataclasses import replace
from pathlib import Path

from target import CLEAR_LOOP, SUPERVISOR, cut, image, native, once, specialize


class Continuation(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        data = image.snapshot(
            Path(os.environ.get("FORM_OS_IMAGES", image.ROOT / ".lake/serverless"))
        )
        cls.fip = native.procedures(data, image.USER)
        cls.graph = native.emit(native.procedures(data, image.KERNEL) | cls.fip)

    def change(self, name, index, **fields):
        procedure = self.fip[name]
        rows = procedure.rows.copy()
        rows[index] = replace(rows[index], **fields)
        return {**self.fip, name: replace(procedure, rows=rows)}

    def test_entry(self):
        self.assertEqual(cut(self.fip).name, "fpSchedule")
        body = specialize(self.graph, self.fip)
        self.assertEqual(body.count("suspend_sweep(d, v5)"), 1)
        self.assertEqual(body.count("v5 = state(d)->failed; goto L2;"), 1)
        for name in self.fip.keys() | SUPERVISOR:
            signature = f"static NOINLINE ulong F_{name}("
            self.assertIn("TICK();", body.split(signature)[1].split("\n}")[0])
        self.assertIn(
            "return fault(d, BAD_TARGET);",
            body.split("ulong F_fdReady(")[1].split("\n}")[0],
        )

    def test_changed_sweep(self):
        for index, fields in [
            (3, {"args": (2, 8)}),
            (7, {"call": "fpTurn"}),
            (11, {"args": (0, 40)}),
            (14, {"ops": "kcDN"}),
            (15, {"branch": 5}),
            (16, {"args": (32, 1621, 40)}),
        ]:
            with self.subTest(row=index), self.assertRaises(ValueError):
                cut(self.change("fpSchedule", index, **fields))

    def test_caller(self):
        with self.assertRaisesRegex(ValueError, "non-tail"):
            cut(self.change("fpPipeline", 23, args=(8, 0, 0)))
        with self.assertRaisesRegex(ValueError, "caller"):
            cut(self.change("fpAt", 1, call="fpSchedule"))

    def test_drift(self):
        changed = once(
            self.graph, CLEAR_LOOP, CLEAR_LOOP.replace("v1 + 8UL", "v1 + 1UL")
        )
        with self.assertRaisesRegex(ValueError, "boundary"):
            specialize(changed, self.fip)
        for text in ("missing", "L2:L2:"):
            with self.assertRaisesRegex(ValueError, "boundary"):
                once(text, "L2:", "yield")


if __name__ == "__main__":
    unittest.main()
