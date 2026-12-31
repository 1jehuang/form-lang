# /// script
# requires-python = "==3.12.*"
# dependencies = ["numpy==2.5.5"]
# ///
"""Control gates, independent of GPU availability and installed OS images."""

import unittest
from pathlib import Path

import compare
import pairs


class Controls(unittest.TestCase):
    def test_request_abi(self):
        path = Path.home() / "justrust-clean-room/experiments/gpu/examples/palette.rs"
        example = path.read_bytes()
        for jobs in compare.ANSWERS:
            width, data = compare.fixture(example, jobs)
            self.assertEqual(len(data), 1036 * jobs)
            self.assertEqual(width, 262144 if jobs == 1 else 1024)
            with self.assertRaisesRegex(ValueError, "changed Warp request"):
                compare.fixture(example.replace(b"29 * b", b"31 * b"), jobs)
            with self.assertRaisesRegex(ValueError, "object stream"):
                compare.verify(jobs, data)

    def test_live_kvm_result(self):
        data = bytes(range(256)) * 9
        timed = bytes(8) + data
        self.assertTrue(pairs.matches(timed, data))
        self.assertTrue(pairs.matches(b"duration" + data, data))
        for partial in (b"", timed[8:], timed[:-1], timed + b"x"):
            self.assertFalse(pairs.matches(partial, data))
        for offset in (0, 768, 2048, len(data) - 1):
            changed = bytearray(data)
            changed[offset] ^= 1
            self.assertFalse(pairs.matches(timed, changed))

    def test_order(self):
        order = [mode for trial, mode in pairs.trials() if trial > 0 and mode != "relay4"]
        self.assertEqual([t for t, m in pairs.trials() if m == "relay4"], [0, 1, 2, 3])
        for position in range(3):
            self.assertCountEqual(order[position::3], ["inside", "direct", "relay"] * 3)


if __name__ == "__main__":
    unittest.main()
