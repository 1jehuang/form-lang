"""Rename parity, mounted snapshot exclusion and repinned preflight failures."""
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
FORM = HERE.parents[1] / 'form'
KERNEL = HERE.parents[1] / '.lake/serverless/form-kernel'
PROBE = r'''
#include <errno.h>
#include <stdio.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/un.h>
#include <unistd.h>
#define CHECK(x) do { if (!(x)) return __LINE__; } while (0)
static int socket_node(const char *p) {
    struct stat st;
    return !lstat(p, &st) && S_ISSOCK(st.st_mode);
}
int main(int argc, char **argv) {
    int mounted = argc > 1;
    if (mounted) CHECK(!chdir("/tmp"));
    CHECK(!mkdir("src", 0700) && !mkdir("src/sub", 0700));
    FILE *f = fopen("src/ordinary", "w");
    CHECK(f && !fclose(f));
    int fd = socket(AF_UNIX, SOCK_STREAM, 0);
    struct sockaddr_un a = {.sun_family = AF_UNIX, .sun_path = "src/sub/s"};
    CHECK(fd >= 0 && !bind(fd, (struct sockaddr *)&a, sizeof a));
    CHECK(!rename("src/sub/s", "src/sub/live") && socket_node("src/sub/live"));
    CHECK(!close(fd));
    if (mounted) {
        CHECK(!mkdir("/persist/empty", 0700));
        CHECK(!symlink("/persist", "alias"));
        CHECK(rename("src/sub/live", "alias/./s") == -1 && errno == EOPNOTSUPP);
        CHECK(socket_node("src/sub/live") && access("/persist/s", F_OK) == -1 && errno == ENOENT);
        struct stat before, after;
        CHECK(!stat("/persist/empty", &before));
        CHECK(rename("src", "/tmp/../persist/empty") == -1 && errno == EOPNOTSUPP);
        CHECK(!stat("/persist/empty", &after) && before.st_ino == after.st_ino);
        CHECK(socket_node("src/sub/live") && !access("src/ordinary", F_OK));
        CHECK(!mkdir("/persistent", 0700));
    } else CHECK(!mkdir("persistent", 0700));
    CHECK(!rename("src", mounted ? "/persistent/tree" : "persistent/tree"));
    if (mounted) CHECK(!chdir("/"));
    CHECK(socket_node("persistent/tree/sub/live"));
    CHECK(!unlink("persistent/tree/sub/live"));
    if (mounted) {
        CHECK(!rename("persistent/tree", "/persist/empty"));
        CHECK(!access("/persist/empty/ordinary", F_OK));
    }
    puts("socket rename ok");
}
'''


class SocketMove(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()

    def compile_probe(self):
        binary = self.root / 'probe'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary], cwd=self.root,
                       input=PROBE.encode(), check=True, timeout=30)
        return binary

    def test_native(self):
        self.assertEqual(subprocess.check_output([self.compile_probe()], cwd=self.root,
                                                timeout=10), b'socket rename ok\n')

    def test_mounted(self):
        volume = self.root / 'volume'
        volume.mkdir(mode=0o700)
        result = subprocess.run([KERNEL, '--kvm', '--report', '--memory', '512',
                                 '--volume', volume, '--elf', '/probe', self.compile_probe(),
                                 '--', '/probe', 'mounted'], cwd=self.root,
                                stdin=subprocess.DEVNULL, capture_output=True, timeout=45)
        self.assertEqual((result.returncode, result.stdout),
                         (0, b'Form Kernel: x86_64\nsocket rename ok\n\nForm Kernel: exit 0x0 \n'),
                         result.stderr)

    def test_repinned(self):
        for peer in HERE.glob('*.form'):
            shutil.copyfile(peer, self.root / peer.name)
        frame = self.root / 'frame'
        profile = self.root / 'Architecture.form'
        pinned = profile.read_bytes()

        def check():
            return subprocess.run([FORM, '--proof-frame', module + '.form', frame], cwd=self.root,
                                  capture_output=True, timeout=600)

        previous = None
        for source, replacement, plan, changed, law in (
            ('mode = load64 node 32', 'mode = load64 node 24',
             'read64 node (lit 0x20)', 'read64 node (lit 0x18)', 'SocketModeChecked'),
            ('if mode != 0xc000', 'if mode != 0x8000',
             '(lit 0xc000) (inside root', '(lit 0x8000) (inside root', 'SocketModeChecked'),
            ('nsVolumeBlocked v dest', 'nsVolumeBlocked v old',
             'blocked node dest', 'blocked node old', 'SocketPreflightChecked'),
            ('nsVolumeBlocked row dest', 'nsVolumeBlocked row old',
             'blocked row dest', 'blocked row old', 'SocketPreflightChecked'),
            # The file size excludes the NUL; the tree charge includes it.
            # Observe the origin of the moving inode, not a victim or row.
            ('if n <= 2056 goto single', 'if n <= 2057 goto single',
             'lt (lit cawAbsolute) n', 'lt (lit 0x809) n', 'MovePathChecked'),
            ('if n <= 2056 goto single', 'if n <= 2055 goto single',
             'lt (lit cawAbsolute) n', 'lt (lit 0x807) n', 'MovePathChecked'),
            ('n = call nsLen dest\nn = call wireSize n', 'n = call nsLen old\nn = call wireSize n',
             'length dest (fun (len : V) => cost', 'length old (fun (len : V) => cost', 'MovePathChecked'),
            ('x = call nsVolume v', 'x = call nsVolume target',
             'volume node (fun (disk : V) => eq disk z save',
             'volume target (fun (disk : V) => eq disk z save', 'MovePathChecked'),
            ('err = 36\nif n <= 2056', 'err = 95\nif n <= 2056',
             'save (fail 0x24)', 'save (fail 0x5f)', 'MovePathChecked'),
            ('if n <= 2057 goto fits', 'if n <= 2058 goto fits',
             'lt (lit cawNeed) n', 'lt (lit 0x80a) n', 'MovePathChecked'),
            ('if n <= 2057 goto fits', 'if n <= 2056 goto fits',
             'lt (lit cawNeed) n', 'lt (lit 0x808) n', 'MovePathChecked'),
            ('n = call nsVolume v', 'n = call nsVolume row',
             'volume node (fun (disk : V) => eq disk z more',
             'volume row (fun (disk : V) => eq disk z more', 'MovePathChecked'),
            ('len = len + 1\nif save != 0 goto publish', 'len = len + 2\nif save != 0 goto publish',
             'plus (sat n stem) one;', 'plus (sat n stem) (lit 0x2);', 'MovePathChecked'),
            ('x = base + len\nerr = 36', 'x = stem + len\nerr = 36',
             'charge row (plus base size)', 'charge row (plus stem size)', 'MovePathChecked'),
            ('n = call nsVolume v\nif n != 0 goto bad', 'n = call nsVolume v\nif n == 0 goto bad',
             'eq disk z more (fail 0x24)', 'eq disk z (fail 0x24) more', 'MovePathChecked'),
        ):
            with self.subTest(mutation=replacement):
                # Exchange also sees Names. Do not let an earlier paired edit
                # turn the next healthy control into a stale peer rejection.
                for peer in ('Names', 'NamesFlow', 'Exchange', 'RenameFlow'):
                    file = peer + '.form'
                    shutil.copyfile(HERE / file, self.root / file)
                profile.write_bytes(pinned)
                module, flow = (('Names', 'NamesFlow') if law == 'SocketModeChecked'
                                else ('Exchange', 'RenameFlow'))
                if module != previous:
                    valid = check()
                    self.assertEqual(valid.returncode, 0, valid.stderr)
                    good = frame.read_bytes()
                    previous = module
                for file, old, new in [(module + '.form', source, replacement),
                                       (flow + '.form', plan, changed)]:
                    text = (HERE / file).read_text()
                    self.assertEqual(text.count(old), 1)
                    (self.root / file).write_text(text.replace(old, new))
                stale = check()
                digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n',
                                      stale.stderr)
                self.assertIsNotNone(digest, stale.stderr)
                self.assertEqual(stale.returncode, 1)
                self.assertEqual(frame.read_bytes(), good)
                prefix = b'module ' + module.encode() + b' '
                profile.write_bytes(re.sub(rb'(?m)^' + prefix + rb'[0-9a-f]{64}$',
                                           prefix + digest[1], pinned))
                rejected = check()
                self.assertEqual(rejected.returncode, 1)
                self.assertEqual(rejected.stderr, f'declaration {law} failed type checking\n'.encode())
                self.assertEqual(frame.read_bytes(), good)


if __name__ == '__main__':
    unittest.main()
