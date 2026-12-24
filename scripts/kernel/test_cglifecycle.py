"""Live PID and descriptor lifetime checks. Use --native, --kvm or --tcg."""
import argparse
from pathlib import Path
import subprocess
import tempfile
import unittest

from test_apiprobe import BANNER, ENV, KERNEL, archive, run
from test_cgprobe import PROBE as MEMBERSHIP

# Share snapshot, group, move, identity and the guest-only safety checks.
PREFIX, START, _ = MEMBERSHIP.partition('    identity("0::/\\n");')
if not START:
    raise RuntimeError('missing cgprobe guest preamble')
PROBE = PREFIX + START + r'''
    CHECK(!mkdir(SAMPLE, 0755));
    move(SAMPLE P, "0", 0);
    int gate[2];
    CHECK(!pipe(gate));
    pid_t child = fork();
    CHECK(child >= 0);
    if (!child) {
        char byte;
        CHECK(!close(gate[1]));
        CHECK(read(gate[0], &byte, 1) == 1 && byte == 'x');
        CHECK(!strcmp(snapshot("/proc/self/cgroup"), "0::/sample\n"));
        _exit(0);
    }
    CHECK(!close(gate[0]));
    char proc[64], pid[32];
    snprintf(proc, sizeof(proc), "/proc/%d/cgroup", child);
    int n = snprintf(pid, sizeof(pid), "%d\n", child);
    move(ROOT P, "0", 0);
    identity("0::/\n");
    CHECK(!strcmp(snapshot(proc), "0::/sample\n"));
    group(SAMPLE, child, 0, 1);
    // Same basename outside the hierarchy must be ordinary file data.
    int file = open(P, O_CREAT | O_EXCL | O_WRONLY, 0600);
    CHECK(file >= 0 && write(file, pid, n) == n && !close(file));
    CHECK(!strcmp(snapshot(P), pid) && !unlink(P));
    CHECK(!strcmp(snapshot(proc), "0::/sample\n"));
    move(ROOT P, pid, 0);
    CHECK(!strcmp(snapshot(proc), "0::/\n"));
    group(SAMPLE, 0, 0, 0);

    int stale = open(SAMPLE P, O_WRONLY);
    CHECK(stale >= 0 && !rmdir(SAMPLE) && !mkdir(SAMPLE, 0755));
    int fresh = open(SAMPLE P, O_WRONLY);
    CHECK(fresh >= 0);
    CHECK(open(SAMPLE "/cgroup.type", O_WRONLY) == -1 && errno == EACCES);
    int control = open(SAMPLE "/cgroup.type", O_RDONLY);
    CHECK(control >= 0 && write(control, pid, n) == -1 && errno == EBADF);
    CHECK(!close(control));
    CHECK(!strcmp(snapshot(proc), "0::/\n"));
    CHECK(write(stale, pid, n) == -1 && errno == EBADF && !close(stale));
    CHECK(!strcmp(snapshot(proc), "0::/\n"));
    group(SAMPLE, 0, 0, 0);
    CHECK(write(fresh, pid, n) == n && !close(fresh));
    CHECK(!strcmp(snapshot(proc), "0::/sample\n"));
    group(SAMPLE, child, 0, 1);
    identity("0::/\n");
    CHECK(write(gate[1], "x", 1) == 1 && !close(gate[1]));
    int status;
    CHECK(waitpid(child, &status, 0) == child && status == 0);
    CHECK(open(proc, O_RDONLY) == -1 && errno == ENOENT);
    move(SAMPLE P, pid, ESRCH);
    group(SAMPLE, 0, 0, 0);
    CHECK(!rmdir(SAMPLE));
}

int main(int argc, char **argv) {
    CHECK(argc == 2);
    if (!strcmp(argv[1], "root")) guest();
    else {
        CHECK(!strcmp(argv[1], "native"));
        CHECK(!strcmp(snapshot("membership"), "0::/sample\n"));
        CHECK(members(snapshot("leaders"), 12, 0));
    }
    puts("cglifecycle:ok");
    return 37;
}
'''
class CgLifecycle(unittest.TestCase):
    backend = None

    def test_lifecycle(self):
        with tempfile.TemporaryDirectory() as tmp:
            base = Path(tmp).resolve()
            root = base / 'root'
            (root / 'proc').mkdir(parents=True)
            subprocess.run(['cc', '-static', '-O2', '-Wall', '-Werror', '-x', 'c', '-', '-o', root / 'init'],
                           input=PROBE.encode(), env=dict(ENV, TMPDIR=str(base)),
                           cwd=base, timeout=20, check=True)
            native = [root / 'init', 'native']
            membership = base / "membership"
            membership.write_bytes(b"0::/sample\n")
            leaders = base / "leaders"
            leaders.write_bytes(b"12\n")
            self.assertEqual(run(native, base, 10), (37, b'cglifecycle:ok\n', b''))
            for bad in (b"0::/\n", b"0::/sample", b"0::/sample\n\0", b"0::/sample\nextra"):
                membership.write_bytes(bad)
                code, out, err = run(native, base, 10)
                self.assertEqual((code, err), (1, b''), bad)
                self.assertTrue(out.startswith(b'failed line '), out)
            if self.backend == '--native':
                return
            image = base / 'boot.cpio'
            archive(root, image)
            for backend in ((self.backend,) if self.backend else ('--kvm', '--tcg')):
                with self.subTest(backend=backend):
                    args = [KERNEL, backend, '--report', '--memory', '512', '--initramfs', image,
                            '--root', '--', '/init', 'root']
                    self.assertEqual(run(args, base, 600),
                                     (37, BANNER + b'cglifecycle:ok\n\nForm Kernel: exit 0x25 \n', b''))


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    backend = parser.add_mutually_exclusive_group(required=True)
    for flag in ('--native', '--kvm', '--tcg'):
        backend.add_argument(flag, dest='backend', action='store_const', const=flag)
    CgLifecycle.backend = parser.parse_args().backend
    unittest.main(argv=[__file__])
