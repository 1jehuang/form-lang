"""Run the actual niri-fb loop on synthetic XImages, evdev records and RAM."""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest


class NiriFB(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        scratch = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        cls.addClassCleanup(scratch.cleanup)
        cls.work = Path(scratch.name).resolve()
        cls.env = dict(PATH='/usr/bin:/bin', LC_ALL='C', HOME=str(cls.work), TMPDIR=str(cls.work))
        source = Path(__file__).resolve().with_name('niri_fb_vectors.c')
        # No libX11 linkage. The fixture replaces the guest's entire I/O boundary.
        subprocess.run(['clang', '-std=gnu11', '-O2', '-Wall', '-Wextra', '-Werror',
                        '-Wno-unused-parameter', source, '-o', 'vectors'], cwd=cls.work,
                       env=cls.env, input=b'', check=True, timeout=60)

    def run_case(self, w=640, h=480, line=2688, reverse=0, fault='', error=None, ready=False):
        # Independent aspect-fit oracle. The C fixture checks every visible word,
        # both borders, padding and exact transferred byte counts for three frames.
        vw, vh = min(w, h * 8 // 5), min(h, w * 5 // 8)
        args = map(str, (w, h, line, reverse, vw, vh, fault))
        proc = subprocess.run(['./vectors', *args], cwd=self.work, env=self.env,
                              input=b'', capture_output=True, timeout=15)
        messages = ['niri-fb: ready'] if ready or not error else []
        if error:
            messages.append('niri-fb: ' + error)
        self.assertEqual((proc.returncode, proc.stdout, proc.stderr.splitlines()),
                         (int(bool(error)), b'', [m.encode() for m in messages]))

    def test_aspect_fit_and_key_round_trip(self):
        for mode in ((640, 480, 2560), (643, 481, 2688), (1280, 800, 5120),
                     (1365, 768, 5632), (2880, 1800, 12288), (4096, 2160, 16384)):
            for reverse in (0, 1):
                with self.subTest(mode=mode, reverse=reverse):
                    self.run_case(*mode, reverse)

    def test_reject_framebuffer_layout(self):
        for bad in ({'w': 639}, {'w': 4097, 'line': 16384}, {'h': 479}, {'h': 2161},
                    {'line': 2556}, {'line': 2561}, {'line': 16388}, {'fault': 'extent'},
                    {'fault': 'order'}, {'fault': 'id'}, {'fault': 'offset'}):
            with self.subTest(bad=bad):
                self.run_case(**bad, error='unsupported framebuffer')

    def test_reject_before_ready(self):
        for fault, error in (('remote', 'expected local guest Xvfb'),
                             ('auth', 'expected local guest Xvfb'),
                             ('no-f12', 'keyboard unavailable'),
                             ('xtest', 'expected 1280x800x24 Xvfb with DAMAGE and XTEST'),
                             ('ambiguous', 'cannot focus desktop'),
                             ('read', 'screen snapshot failed')):
            with self.subTest(fault=fault):
                self.run_case(fault=fault, error=error)
        for fault in ('write', 'stride', 'mask', 'depth', 'endian'):
            with self.subTest(fault=fault):
                self.run_case(fault=fault, error='screen update failed')

    def test_errors_restore_and_fail(self):
        for fault in ('dropped', 'code', 'short', 'value', 'eof', 'inject'):
            with self.subTest(fault=fault):
                self.run_case(fault=fault, error='keyboard input failed', ready=True)
        for fault, error in (('lost', 'lost desktop'), ('interrupt', 'session interrupted'),
                             ('hangup', 'endpoint closed'), ('disconnect', 'Xvfb disconnected'),
                             ('release', 'X11 input cleanup failed'),
                             ('restore', 'restore failed'), ('terminal', 'restore failed')):
            with self.subTest(fault=fault):
                self.run_case(fault=fault, error=error, ready=True)


if __name__ == '__main__':
    unittest.main()
