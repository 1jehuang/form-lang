"""Regression tests for the exact paired image, no GPU and no cloud jobs."""

import os
import struct
import subprocess as sp
import tempfile
import unittest
from pathlib import Path

import image
import timing


class EventTimes(unittest.TestCase):
    def test_in_order_chain(self):
        stamps = [(0, 5), (8, 12), (12, 13), (14, 21), (21, 23)]
        r = timing.profile(stamps, 2, 25)
        self.assertTrue(r["span_valid"])
        self.assertEqual((r["os_us"], r["compile_us"], r["handoff_us"]), (0.009, 0.007, 0.003))
        self.assertEqual((r["device_us"], r["raw_span_us"]), (0.019, 0.023))

    def test_bad_clocks(self):
        r = timing.profile([(0, 5), (108, 112)], 2, 15)
        self.assertFalse(r["span_valid"])
        self.assertEqual((r["device_us"], r["raw_span_us"]), (0.009, 0.112))
        overlap = timing.profile([(0, 5), (4, 9), (12, 16)], 3, 20)
        self.assertFalse(overlap["span_valid"])
        for stamps, slices in [([(9, 2)], 1), ([(0, 21)], 1), ([(0, 5)], 2)]:
            with self.assertRaises(ValueError):
                timing.profile(stamps, slices, 20)


class ApplianceImage(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.path = Path(os.environ.get("FORM_OS_IMAGES", image.ROOT / ".lake/serverless"))
        cls.data = image.snapshot(cls.path)

    def test_sites(self):
        with tempfile.TemporaryDirectory(dir=os.environ.get("JCODE_SCRATCH_DIR")) as root:
            path = Path(root)
            limits = image.build(self.data, path)
            self.assertEqual(limits["SITE_COUNT"] * 16, (path / "tape").stat().st_size)
            self.assertEqual(
                (limits["K_BYTES"] + limits["U_BYTES"]) * 4, (path / "map").stat().st_size
            )
            self.assertLess(limits["KERNELTRAP"], limits["U_OFFSET"])
            self.assertGreater(limits["FPSCHEDULE"], limits["U_OFFSET"])
            self.assertEqual((path / "init").read_bytes(), self.data["form-fip"])

    def test_stale_artifact(self):
        with tempfile.TemporaryDirectory(dir=os.environ.get("JCODE_SCRATCH_DIR")) as root:
            path = Path(root)
            for name, body in self.data.items():
                (path / name).write_bytes(body)
            adapter = (self.path / "form-os").read_bytes()
            (path / "form-os").write_bytes(adapter)
            with (path / "form-kernel.model").open("ab") as dst:
                dst.write(b"\n")
            with self.assertRaisesRegex(ValueError, "image set"):
                image.snapshot(path)
            (path / "form-kernel.model").write_bytes(self.data["form-kernel.model"])
            for key, diagnostic in [(b" sources=", "stale Form OS"), (b" profile=", "stock FIP")]:
                pos = adapter.index(key) + len(key)
                digit = b"1" if adapter[pos] == ord("0") else b"0"
                (path / "form-os").write_bytes(adapter[:pos] + digit + adapter[pos + 1 :])
                with self.assertRaisesRegex(ValueError, diagnostic):
                    image.snapshot(path)
            (path / "form-os").write_bytes(adapter.replace(b" sources=", b" sources=0", 1))
            with self.assertRaisesRegex(ValueError, "publisher stamp"):
                image.snapshot(path)

    def test_executable_mappings(self):
        for name, base, fmt, stride, offset, flags in [
            ("form-fip", image.USER, "<Q", 56, 8, 4),
            ("form-kernel.elf", image.KERNEL, "<I", 32, 4, 24),
        ]:
            elf = self.data[name]
            table = struct.unpack_from(fmt, elf, 24 + struct.calcsize(fmt))[0]
            text = table + stride
            for where, message in [
                (24, "ELF headers"),
                (text + offset, "executable mapping"),
                (text + flags, "segment permissions"),
            ]:
                changed = bytearray(elf)
                changed[where] ^= 2
                with self.assertRaisesRegex(ValueError, message):
                    image.segments(changed, base)

    def test_instruction_mismatch(self):
        # Linked bytes, raw window and direct jump destinations all matter,
        # even when the shape of the function and size of its model agree.
        model = self.data["form-fip.model"]
        for old, new, error in [
            (b"488b3c24", b"488b3d24", "linked instruction"),
            (b" I q 3b ", b" I q 3a ", "transfer mismatch"),
        ]:
            self.assertIn(old, model)
            changed = {**self.data, "form-fip.model": model.replace(old, new, 1)}
            with self.assertRaisesRegex(ValueError, error):
                image.lower(changed, image.USER, 0, {})
        elf = bytearray(self.data["form-fip"])
        elf[0x1001] ^= 1
        changed = {
            **self.data,
            "form-fip": elf,
            "form-fip.model": model.replace(
                image.digest(self.data["form-fip"]).encode(), image.digest(elf).encode(), 1
            ),
        }
        with self.assertRaisesRegex(ValueError, "machine veneer"):
            image.lower(changed, image.USER, 0, {})

    def test_public_ramdisk(self):
        app = self.data["form-fip"]
        for args in ([], ["relay"], ["call", "3:counter"], ["2:first", "lower"]):
            header = image.archive_header(len(app), args, 0)
            self.assertEqual(len(header), 4096)
            # Cross-check against the trusted Form host packer. It doesn't
            # take stdin in standalone mode, so clear just its stdin pointer.
            struct.pack_into("<Q", header, 56, 0)
            expected = sp.check_output(
                [
                    self.path / "pack",
                    "3000",
                    "0",
                    str(1 + len(args)),
                    "0",
                    "/init",
                    *args,
                    "/init",
                    self.path / "form-fip",
                ],
                timeout=10,
            )
            self.assertEqual(header + app, expected)
        n = 1036 * 1024
        header = image.archive_header(len(app), ["relay"], n)
        self.assertEqual(struct.unpack_from("<Q", header, 8)[0], 4096 + len(app) + n)
        self.assertEqual(struct.unpack_from("<Q", header, 56)[0], 4096 + len(app))
        self.assertEqual(len(image.multiboot(4096 + len(app) + n)), 80)
        for bad in (-1, n + 1):
            with self.assertRaisesRegex(ValueError, "input limit"):
                image.archive_header(len(app), ["relay"], bad)
        maximum = (2 << 20) - 4096 - len(app)
        stream = image.archive_header(len(app), ["relay"], maximum, stream=True)
        self.assertEqual(struct.unpack_from("<Q", stream, 8)[0], 2 << 20)
        self.assertEqual(stream[16:], header[16:])
        for args, size in [(["upper"], 1), (["relay"], -1), (["relay"], maximum + 1)]:
            with self.assertRaises(ValueError):
                image.archive_header(len(app), args, size, stream=True)

    def test_cpu_os(self):
        # Exercise the same ELF through the unchanged VM supervisor, never
        # directly as a native host process. Only public test fixtures.
        binary = bytes(range(256)) * 256 + b"\0"
        for args, raw, want in [
            (["upper", "mask"], b"hello 12\n", b"HELLO ##\n"),
            (["call", "3:counter"], b"++?-7-!x\n", b"1221760?\n"),
            (["2:first", "lower"], b"ABCD\nEFGH\n", b"abcd\n"),
            (["relay"], b"", b""),
            (["relay"], binary, binary),
        ]:
            reply = sp.check_output(
                [self.path / "form-os", "--memory", "128", *args], input=raw, timeout=40
            )
            self.assertEqual(reply, want)


if __name__ == "__main__":
    unittest.main()
