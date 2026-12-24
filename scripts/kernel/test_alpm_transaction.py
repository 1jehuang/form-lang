"""Offline stock libalpm transactions in a disposable private root."""
import io
import os
from pathlib import Path
import subprocess
import tarfile
import tempfile
import unittest

KERNEL = Path(__file__).resolve().parents[2] / '.lake/serverless/form-kernel'
HELPER = r'''
#include <alpm.h>
#include <errno.h>
#include <stdio.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>
#define CHECK(x) do { if (!(x)) { fprintf(stderr, "%s: %s (%s)\n", #x, \
    alpm_strerror(h ? alpm_errno(h) : err), strerror(errno)); return 1; } } while (0)

int main(int argc, char **argv) {
    alpm_errno_t err = ALPM_ERR_OK;
    alpm_handle_t *h = NULL;
    char root[4096], db[4096], file[4096];
    CHECK(argc == 4 && strlen(argv[1]) < sizeof(root) - 32);
    sprintf(root, "%s/root", argv[1]);
    sprintf(db, "%s/db", argv[1]);
    sprintf(file, "%s/root/item", argv[1]);
    CHECK(mkdir(root, 0700) == 0 && mkdir(db, 0700) == 0);
    const char *versions[] = {NULL, "1-1", "2-1", NULL};
    for (int i = 0; i < 4; ++i) {
        // Reopen to check persisted metadata rather than the transaction cache.
        h = alpm_initialize(root, db, &err);
        CHECK(h);
        alpm_db_t *local = alpm_get_localdb(h);
        CHECK(local);
        alpm_pkg_t *installed = alpm_db_get_pkg(local, "form-probe");
        if (versions[i]) {
            CHECK(installed && !strcmp(alpm_pkg_get_version(installed), versions[i]));
            CHECK(alpm_filelist_contains(alpm_pkg_get_files(installed), "item"));
            FILE *f = fopen(file, "rb");
            CHECK(f);
            char bytes[8];
            CHECK(fread(bytes, 1, sizeof(bytes), f) == 3 && feof(f));
            CHECK(!memcmp(bytes, versions[i], 3) && fclose(f) == 0);
        } else {
            struct stat st;
            CHECK(!installed && !alpm_db_get_pkgcache(local));
            CHECK(lstat(file, &st) == -1 && errno == ENOENT);
        }
        puts(versions[i] ? versions[i] : "empty");
        fflush(stdout);
        if (i < 3) {
            CHECK(alpm_trans_init(h, ALPM_TRANS_FLAG_NOHOOKS | ALPM_TRANS_FLAG_NOSCRIPTLET) == 0);
            if (i < 2) {
                alpm_pkg_t *pkg = NULL;
                CHECK(alpm_pkg_load(h, argv[i+2], 1, 0, &pkg) == 0);
                CHECK(alpm_add_pkg(h, pkg) == 0);
            } else {
                CHECK(alpm_remove_pkg(h, installed) == 0);
            }
            alpm_list_t *data = NULL;
            CHECK(alpm_trans_prepare(h, &data) == 0);
            CHECK(alpm_trans_commit(h, &data) == 0);
            CHECK(alpm_trans_release(h) == 0);
        }
        if (alpm_release(h) != 0) return 1;
    }
    return 0;
}
'''


def package(path, version, name):
    metadata = f'pkgname = {name}\npkgver = {version}\narch = any\nsize = 3\n'
    with tarfile.open(path, 'w', format=tarfile.USTAR_FORMAT) as archive:
        for member, data in [('.PKGINFO', metadata.encode()), ('item', version.encode())]:
            info = tarfile.TarInfo(member)
            info.size = len(data)
            info.uid, info.gid = os.getuid(), os.getgid()
            archive.addfile(info, io.BytesIO(data))


class AlpmTransaction(unittest.TestCase):
    def exercise(self, guest=False, wrong=False):
        self.assertNotIn(0, (os.getuid(), os.geteuid()))
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            work = Path(tmp)
            env = dict(PATH='/usr/bin:/bin', LC_ALL='C', HOME=tmp, TMPDIR=tmp, TZ='UTC0')
            exe = work / 'probe'
            subprocess.run(['/usr/bin/cc', '-x', 'c', '-', '-lalpm', '-o', exe],
                           cwd=work, env=env, input=HELPER, text=True, check=True, timeout=20)
            first, second = work / 'one.pkg.tar', work / 'two.pkg.tar'
            package(first, '1-1', 'form-wrong' if wrong else 'form-probe')
            package(second, '2-1', 'form-probe')
            cmd = [exe, work, first, second]
            if guest:
                cmd = [KERNEL, '--kvm', '--memory', '512', '--wall-ms', '15000',
                       '--elf', '/probe', exe, '--file', '/one.pkg.tar', first,
                       '--file', '/two.pkg.tar', second, '--env', 'HOME=/tmp',
                       '--env', 'TMPDIR=/tmp', '--env', 'TZ=UTC0', '--',
                       '/probe', '/tmp', '/one.pkg.tar', '/two.pkg.tar']
            result = subprocess.run(cmd, cwd=work, env=env, text=True, timeout=30,
                                    stdin=subprocess.DEVNULL, capture_output=True)
            if wrong:
                self.assertEqual(result.returncode, 1, result)
                self.assertIn('installed && !strcmp', result.stderr)
                return
            self.assertEqual(result.returncode, 0, result)
            self.assertEqual(result.stdout, 'empty\n1-1\n2-1\nempty\n')
            return result.stdout

    def test_native(self):
        self.exercise()

    def test_wrong_package(self):
        self.exercise(wrong=True)

    def test_guest(self):
        self.assertEqual(self.exercise(), self.exercise(guest=True))


if __name__ == '__main__':
    unittest.main()
