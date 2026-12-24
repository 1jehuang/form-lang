"""Boot proc registration: native invariants, guest-only omission and proof guards."""
import subprocess
import unittest

import test_machine
import test_procboot

PROBE = r'''
#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <sys/stat.h>
#include <unistd.h>
#define CHECK(x) do { if (!(x)) return __LINE__; } while (0)
int main(int argc, char **argv) {
    struct stat st;
    CHECK(!stat("/proc/self/fd", &st) && S_ISDIR(st.st_mode));
    CHECK(!stat("/proc/self/status", &st) && S_ISREG(st.st_mode));
    CHECK(!stat("/proc/self/statm", &st) && S_ISREG(st.st_mode));
    CHECK(!stat("/proc/sys/kernel/pid_max", &st) && S_ISREG(st.st_mode));
    if (argc == 2) {
        CHECK(stat("/proc/self/stat", &st) == -1 && errno == ENOENT);
    } else {
        CHECK(!stat("/proc/self/stat", &st) && S_ISREG(st.st_mode));
    }
    CHECK(open("/proc/self/not_a_proc_entry", O_CREAT | O_EXCL | O_WRONLY, 0600) == -1);
    CHECK(stat("/proc/self/not_a_proc_entry", &st) == -1 && errno == ENOENT);
    CHECK(unlink("/proc/self/status") == -1);
    CHECK(!stat("/proc/self/status", &st) && S_ISREG(st.st_mode));
    puts("registration ok");
    return 0;
}
'''


class ProcRegister(unittest.TestCase):
    setUp = test_procboot.ProcBoot.setUp
    _valid_frame = test_machine.FormApplications._valid_frame
    _assert_repinned_rejected = test_machine.FormApplications._assert_repinned_rejected

    def probe(self):
        binary = self.cwd / 'register'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary], input=PROBE.encode(),
                       cwd=self.cwd, check=True, timeout=30)
        native = subprocess.check_output([binary], cwd=self.cwd, timeout=10)
        self.assertEqual(native, b'registration ok\n')
        return binary, native

    def test_native(self):
        self.probe()

    def test_guest(self):
        binary, native = self.probe()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                run = subprocess.run([test_procboot.KERNEL, backend, '--report', '--memory', '256',
                                      '--elf', '/register', binary, '--', '/register', 'guest'],
                                     cwd=self.cwd, capture_output=True, stdin=subprocess.DEVNULL,
                                     timeout=45)
                self.assertEqual((run.returncode, run.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), run.stderr)

    def test_repinned(self):
        fd = 'p = addr nsDescriptor\nv = call nsDir p 0x416d\nif v == 0 goto bad\n'
        boot = 'v = call procBoot\nif v == 0 goto bad\n'
        for law, old, new, before, after in (
            (b'ApiStopChecked', boot.replace('procBoot', 'apiBoot'),
             boot.splitlines(True)[0].replace('procBoot', 'apiBoot'),
             'requireNode mounted groups', 'groups'),
            (b'GroupStopChecked', boot.replace('procBoot', 'cgSeed'),
             boot.splitlines(True)[0].replace('procBoot', 'cgSeed'),
             'requireNode ready ingest', 'ingest'),
            (b'ProcStopChecked', boot, 'v = call procBoot\n',
             'requireNode ok start', 'start'),
            (b'BootOrderChecked', fd + boot, boot + fd,
             'let registered := procBoot (fun (ok : V) => requireNode ok start);\n'
             '  let procDirs := systemDir nsProc (systemDir nsSelf (systemDir nsDescriptor registered));',
             'let registered := procBoot (fun (ok : V) => requireNode ok (systemDir nsDescriptor start));\n'
             '  let procDirs := systemDir nsProc (systemDir nsSelf registered);'),
        ):
            with self.subTest(law=law):
                baseline = self._valid_frame('Names')
                for name, src, dst in [('Names.form', old, new), ('NamesFlow.form', before, after)]:
                    path = self.cwd / name
                    text = path.read_text()
                    self.assertEqual(text.count(src), 1)
                    path.write_text(text.replace(src, dst))
                self._assert_repinned_rejected(baseline, law)


if __name__ == '__main__':
    unittest.main()
