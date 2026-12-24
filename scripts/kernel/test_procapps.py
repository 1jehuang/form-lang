"""Compare stock Python's proc snapshots across fork on Linux and Form."""
from pathlib import Path
import subprocess
import sys
import sysconfig
import unittest

# Compare identical initial environment vectors, including the launcher's defaults.
DEFAULTS = {'PATH': '/usr/bin:/bin', 'LANG': 'C', 'HOME': '/tmp'}
ENV = {'PROC_LABEL': 'alpha beta', 'PROC_PAIR': 'x=y'}
PROBE = r'''
import os, sys

def read(name):
    with open('/proc/self/' + name, 'rb') as f:
        return f.read()

def snapshot(role):
    assert read('cmdline') == b''.join(os.fsencode(a) + b'\0' for a in sys.orig_argv)
    assert read('environ') == b'PATH=/usr/bin:/bin\0LANG=C\0HOME=/tmp\0PROC_LABEL=alpha beta\0PROC_PAIR=x=y\0', 'environment mismatch'
    status = dict(line.split(b':', 1) for line in read('status').splitlines())
    assert int(status[b'Pid']) == int(status[b'Tgid']) == os.getpid()
    assert int(status[b'PPid']) == os.getppid()
    raw = read('auxv')
    assert len(raw) % 16 == 0 and raw.endswith(bytes(16))
    words = memoryview(raw).cast('Q')
    aux = dict(zip(words[::2], words[1::2]))
    assert aux[6] == 4096 and aux[11] == os.getuid()
    executable = False
    for line in read('maps').splitlines():
        span, mode, *_ = line.split()
        lo, hi = (int(x, 16) for x in span.split(b'-'))
        assert lo < hi
        if lo <= aux[9] < hi:  # AT_ENTRY belongs to an executable mapping
            executable = mode[2:3] == b'x'
    assert executable
    print(role, sys.argv[1], flush=True)

parent = os.getpid()
snapshot('parent')
child = os.fork()
if not child:
    assert os.getpid() != parent and os.getppid() == parent
    snapshot('child')
    os._exit(0)
assert os.waitpid(child, 0) == (child, 0)
assert os.getpid() == parent
snapshot('resumed')
'''
CMD = [sys.executable, '-IBS', '-c', PROBE, 'proc snapshot']


class ProcApps(unittest.TestCase):
    def native(self):
        out = subprocess.check_output(CMD, env=dict(DEFAULTS, **ENV), text=True, timeout=15)
        self.assertEqual(out, 'parent proc snapshot\nchild proc snapshot\nresumed proc snapshot\n')
        return out

    def test_native(self):
        self.native()

    def test_wrong_environment(self):
        result = subprocess.run(CMD, env=dict(DEFAULTS | ENV, PROC_PAIR='wrong'), capture_output=True,
                                text=True, timeout=15)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn('AssertionError: environment mismatch', result.stderr)

    def test_guest(self):
        import test_machine
        expected = test_machine.FormKernel.banner.decode() + self.native()
        lib = Path(sysconfig.get_path('stdlib'))
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                app = test_machine.FormApplications()
                self.addCleanup(app.doCleanups)
                app.setUp()
                app.args[1:] = [backend, '--report', '--memory', '512']
                app.elf(sys.executable)
                app.elf(next((lib / 'lib-dynload').glob('math.*.so')))
                for directory in (lib, lib / 'encodings'):
                    for source in sorted(directory.glob('*.py')):
                        app.data(source)
                self.assertEqual(app.launch(*CMD, **ENV), expected)


if __name__ == '__main__':
    unittest.main()
