"""Run the same built browser and desktop help pages on Linux and Form KVM.

Requires the existing form-kernel launcher, /dev/kvm, bubblewrap and cpio.
Set FORM_BROWSER to test a different trusted local build.
"""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "scripts/kernel"))
from browser_guest import stage_native
import test_distro_boot as boot
sys.path.pop(0)

BROWSER = Path(os.getenv("FORM_BROWSER", HERE / "out/form-browser")).resolve()
PROGRAM = "/usr/bin/form-browser"
HOME_PAGE = "/usr/share/form-help/index.html"


class BrowserGuestTest(unittest.TestCase):
    def dump(self, work, launcher, timeout):
        args = [PROGRAM, HOME_PAGE, "--action", "tab", "--action", "enter", "--dump"]
        result = subprocess.run([*launcher, "--", *args], cwd=work, env=boot.ENV,
                                input=b"", capture_output=True, timeout=timeout)
        self.assertEqual((result.returncode, result.stderr), (0, b""),
                         f"{launcher[0]}: stdout={result.stdout[:200]!r}")
        return result.stdout

    def test_help_navigation(self):
        with tempfile.TemporaryDirectory(dir=os.getenv("JCODE_SCRATCH_DIR")) as tmp:
            work = Path(tmp).resolve()
            root, image = work / "root", work / "browser.cpio"
            root.mkdir()
            boot.base_tree(root, ())
            (root / "proc").mkdir()
            (root / "dev").mkdir()
            stage_native(root, BROWSER)
            self.assertFalse(list((root / "usr/lib").glob("libQt*")))
            boot.archive(root, image)

            # Linux sees only the staged tree. Form receives only a newc archive,
            # no network grants, host files, display sockets or shared volume.
            native = self.dump(work, ["bwrap", "--unshare-all", "--new-session", "--die-with-parent",
                                      "--ro-bind", root, "/", "--proc", "/proc", "--dev", "/dev",
                                      "--chdir", "/"], timeout=15)
            page = json.loads(native)
            self.assertEqual(page["title"], "Tools")
            self.assertIn("form --check --kind rows /double.form", " ".join(d["text"] for d in page["draws"]))
            guest = self.dump(work, [boot.KERNEL, "--kvm", "--memory", "384", "--tasks", "8",
                                     "--wall-ms", "30000", "--output-bytes", "1048576",
                                     "--initramfs", image], timeout=40)
            self.assertEqual(guest, native)


if __name__ == "__main__":
    unittest.main()
