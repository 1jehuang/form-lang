"""Guest volume contracts. Run after the admitted build with direct KVM.

    python3 -B -m unittest test_volume

VolumeProofs only needs the bootstrap form compiler and the kernel sources.
"""
import fcntl
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

import test_machine


def vault_image(payload):
    # VaultDisk and volSum. Guest stream validation comes after this gate.
    checksum = 1
    for byte in payload:
        checksum = (checksum * 65599 + byte) & 0xffffffff
    return b'FRMDISK1' + len(payload).to_bytes(8, 'little') + checksum.to_bytes(8, 'little') + payload


class VolumeProofs(unittest.TestCase):
    _valid_frame = test_machine.FormApplications._valid_frame
    _assert_repinned_rejected = test_machine.FormApplications._assert_repinned_rejected
    _check_flows = test_machine.FormApplications._check_flows

    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name)

    def test_guards(self):
        self._check_flows('Volume', [
            (b'volumeBytes_send', b'if rc != part', b'if rc == part'),
            (b'volumePath_scan', b'if len > 255', b'if len > 256'),
            (b'volumeShape', b'kind != 0xa000', b'kind != 0x2000'),
        ])
        self._check_flows('VolumeRead', [
            (b'volumeRestore_again', b'if size > left', b'if size < left'),
            (b'volumeRestore_again', b'if off != total', b'if off == total'),
            (b'volumeInstall_alloc', b'if ok != size', b'if ok == size'),
            (b'volumeTree_again', b'if ok == 0', b'if ok != 0'),
            (b'volumeMount', b'store64 s first 40', b'store64 s first 32'),
        ])
        self._check_flows('VolumeWrite', [
            (b'volumeRow_send', b'67108752 - off', b'67108864 - off'),
            (b'volumeSync_again', b'if path == 0', b'if path != 0'),
        ])

    def test_commit_and_scope_survive_replanning(self):
        for law, source, replacement, plan, changed in [
            ('VolumeCommitChecked', 'call devIO 5 off', 'call devIO 4 off',
             'cdevIO (lit 0x5)', 'cdevIO (lit 0x4)'),
            ('VolumeScopeChecked', 'call nsInside root path', 'call nsInside path root',
             'cnsInside root path17', 'cnsInside path17 root'),
        ]:
            with self.subTest(law=law):
                baseline = self._valid_frame('VolumeWrite')
                for file, old, new in [('VolumeWrite', source, replacement),
                                       ('VolumeWriteFlow', plan, changed)]:
                    path = self.cwd / (file + '.form')
                    raw = path.read_bytes()
                    self.assertEqual(raw.count(old.encode()), 1)
                    path.write_bytes(raw.replace(old.encode(), new.encode()))
                self._assert_repinned_rejected(baseline, law.encode())


class VolumeKVM(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name).resolve()
        self.volume = self.cwd / 'store'
        self.volume.mkdir(mode=0o700)
        self.binary = test_machine.FormKernel.artifacts / 'form-kernel'
        self.args = [self.binary, '--kvm', '--report', '--memory', '512', '--volume', self.volume]

    def python(self, code, status=0):
        exe = '/usr/bin/python3'
        lib = Path(subprocess.check_output([exe, '-IBS', '-c',
                   'import sysconfig; print(sysconfig.get_path("stdlib"))'],
                   stdin=subprocess.DEVNULL, text=True, timeout=5,
                   env={'PATH': '/usr/bin:/bin'}).strip())
        self.assertEqual(lib.parent, Path('/usr/lib'))
        args = [*self.args, '--elf', exe, exe]
        for package in ('.', 'encodings'):
            for source in sorted((lib / package).glob('*.py')):
                args.extend(['--file', source, source])
        result = subprocess.run([*args, '--', exe, '-IBS', '-c', 'import os\n' + code],
                                stdin=subprocess.DEVNULL, capture_output=True, cwd=self.cwd,
                                timeout=45, env={'PATH': '/usr/bin:/bin'})
        self.assertEqual(result.returncode, status, result)
        self.assertTrue(result.stdout.endswith(f'Form Kernel: exit {status:#x} \n'.encode()), result)

    def test_round_trip(self):
        self.python('''
assert not os.listdir('/persist')
open('/tmp/transient', 'wb').close()
os.mkdir('/persistent')
open('/persistent/private', 'wb').close()
with open('/persist/early', 'wb') as f:
    f.write(bytes(range(256)) * 129)
os.mkdir('/persist/late')
os.rename('/persist/early', '/persist/late/data')
os.chmod('/persist/late/data', 0o640)
os.utime('/persist/late/data', ns=(12345678910, 1700000001123456789))
os.symlink('late/data', '/persist/link')
open('/persist/empty', 'wb').close()
os.mkdir('/persist/dir')
try:
    os.rename('/persist', '/tmp/moved')
except OSError:
    pass
else:
    raise AssertionError('immutable root renamed')
''')
        self.python('''
assert not os.path.exists('/tmp/transient')
assert not os.path.exists('/persistent')
assert os.readlink('/persist/link') == 'late/data'
st = os.stat('/persist/late/data')
assert (st.st_atime_ns, st.st_mtime_ns) == (12345678910, 1700000001123456789)
assert open('/persist/link', 'rb').read() == bytes(range(256)) * 129
assert os.stat('/persist/late/data').st_mode & 0o777 == 0o640
assert not os.listdir('/persist/dir')
assert os.stat('/persist/empty').st_size == 0
os.unlink('/persist/link')
os.rename('/persist/late', '/persist/renamed')
os.unlink('/persist/renamed/data')
os.rmdir('/persist/renamed')
os.rmdir('/persist/dir')
os.unlink('/persist/empty')
''')
        self.python("assert not os.listdir('/persist')")

    def test_explicit_sync_survives_failure(self):
        for operation in ('fsync', 'fdatasync'):
            with self.subTest(operation=operation):
                self.python(f'''
with open('/persist/item', 'wb', buffering=0) as f:
    f.write(b'{operation}')
    os.{operation}(f.fileno())
    f.write(b'not committed')
os._exit(7)
''', status=7)
                self.python(f"assert open('/persist/item', 'rb').read() == b'{operation}'")

    def test_archive_collision(self):
        exe = '/usr/bin/true'
        result = subprocess.run([*self.args, '--elf', exe, exe, '--file', '/persist/hidden', exe,
                                 '--', exe], cwd=self.cwd, stdin=subprocess.DEVNULL,
                                capture_output=True, timeout=45)
        self.assertNotEqual(result.returncode, 0, result)

    def test_malformed_committed_image(self):
        self.python("open('/persist/file', 'wb').close()")
        entry = self.volume / 'form.volume'
        raw = entry.read_bytes()
        payload = raw[24:]
        self.assertEqual(vault_image(payload), raw)
        name = b'/persist/file'
        self.assertEqual(payload[:8], (0x31564d524f46).to_bytes(8, 'little'))
        self.assertEqual(payload[64:], name + bytes(56))
        # Preserve byte length so rejection cannot rely on a shorter read.
        exe = '/usr/bin/true'
        args = [*self.args, '--elf', exe, exe, '--', exe]
        self.addCleanup(entry.write_bytes, raw)
        # Negative control: a stale checksum must stop before guest boot.
        entry.write_bytes(raw[:-1] + b'\x01')
        self.assert_host_rejected(args)
        for reason, offset, changed in [
            ('escape', 64, b'/persist/../x'),
            ('embedded NUL', 64, b'/persist/a\0bc'),
            ('missing parent', 64, b'/persist/a/bb'),
            ('prefix', 64, b'/persistX/abc'),
            ('device', 16, (0x21b6).to_bytes(8, 'little')),
            ('size', 24, bytes([255]) * 8),
            ('nanoseconds', 40, (10**9).to_bytes(8, 'little')),
            ('footer', 64 + len(name) + 48, b'\x01'),
        ]:
            with self.subTest(reason=reason):
                broken = vault_image(payload[:offset] + changed + payload[offset + len(changed):])
                self.assertNotEqual(raw, broken)
                entry.write_bytes(broken)
                result = subprocess.run(args, cwd=self.cwd, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=45)
                self.assertEqual(result.returncode, 126, result)
                self.assertIn(b'Form Kernel: invalid boot data', result.stdout, result)
                self.assertEqual(entry.read_bytes(), broken)
                self.assertFalse((self.volume / 'form.pending').exists())
        entry.write_bytes(raw)
        result = subprocess.run(args, cwd=self.cwd, stdin=subprocess.DEVNULL,
                                capture_output=True, timeout=45)
        self.assertEqual(result.returncode, 0, result)

    def assert_host_rejected(self, args):
        result = subprocess.run(args, cwd=self.cwd, stdin=subprocess.DEVNULL,
                                capture_output=True, timeout=45)
        self.assertNotEqual(result.returncode, 0, result)
        self.assertIn(b'form-kernel: invalid supervisor or archive', result.stderr, result)
        self.assertNotIn(b'Form Kernel:', result.stdout, result)

    def test_failed_sync_discards_stage(self):
        self.python("open('/persist/old', 'wb').close()")
        image = self.volume / 'form.volume'
        old = image.read_bytes()
        # Exceed the 64 MiB stream budget after staging complete rows.
        self.python("""
os.unlink('/persist/old')
block = b'x' * (1 << 20)
for i in range(65):
    with open('/persist/' + str(i), 'wb', buffering=0) as f:
        assert f.write(block) == len(block)
        if i == 64:
            try:
                os.fsync(f.fileno())
            except OSError as exc:
                assert exc.errno == 5
            else:
                raise AssertionError('oversized volume committed')
os._exit(7)
""", status=7)
        self.assertEqual(image.read_bytes(), old)
        pending = self.volume / 'form.pending'
        self.assertGreater(pending.stat().st_size, 1 << 20)
        self.python("assert os.listdir('/persist') == ['old']")
        self.assertFalse(pending.exists())

    def test_sqlite_reopen(self):
        exe = '/usr/bin/sqlite3'
        args = [arg for arg in self.args if arg != '--report']
        for sql, expected in [
            ('''PRAGMA journal_mode=DELETE; PRAGMA synchronous=FULL;
                CREATE TABLE ledger(id INTEGER PRIMARY KEY, value TEXT UNIQUE);
                BEGIN IMMEDIATE;
                INSERT INTO ledger VALUES (1,'saved'),(2,'second'); COMMIT;''', b'delete\n'),
            ('''BEGIN IMMEDIATE; DELETE FROM ledger WHERE id=1;
                INSERT INTO ledger VALUES (3,'temporary');
                SELECT value FROM ledger ORDER BY id; ROLLBACK;''', b'second\ntemporary\n'),
            ('''SELECT id,value FROM ledger ORDER BY id;
                PRAGMA integrity_check;''', b'1|saved\n2|second\nok\n'),
        ]:
            result = subprocess.run([*args, '--elf', exe, exe, '--', exe, '-init', '/dev/null',
                                     '-batch', '-bail', '/persist/db', sql], cwd=self.cwd,
                                    stdin=subprocess.DEVNULL, capture_output=True, timeout=45,
                                    env={'PATH': '/usr/bin:/bin'})
            self.assertEqual((result.returncode, result.stdout, result.stderr), (0, expected, b''))

    def test_replace_and_reopen(self):
        self.python("with open('/persist/live', 'wb') as f: f.write(b'old')")
        self.python('''
with open('/persist/live', 'rb') as old:
    with open('/persist/new', 'wb') as f:
        f.write(b'new')
    os.replace('/persist/new', '/persist/live')
    assert old.read() == b'old'
    assert open('/persist/live', 'rb').read() == b'new'
''')
        self.python('''
assert os.listdir('/persist') == ['live']
assert open('/persist/live', 'rb').read() == b'new'
''')

    def test_exclusive_and_explicit_grant(self):
        self.python("open('/persist/private', 'wb').close()")
        image = self.volume / 'form.volume'
        original = image.read_bytes()
        other = self.cwd / 'other'
        other.mkdir(mode=0o700)
        exe = '/usr/bin/true'
        granted = self.args
        fd = os.open(self.volume, os.O_DIRECTORY)
        try:
            fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
            self.assert_host_rejected([*granted, '--elf', exe, exe, '--', exe])
            self.args = granted[:-2]
            self.python("assert not os.path.lexists('/persist')")
            self.args = [*granted[:-1], other]
            self.python("assert not os.listdir('/persist'); open('/persist/other', 'wb').close()")
            self.python("assert os.listdir('/persist') == ['other']")
            self.assertEqual(image.read_bytes(), original)
        finally:
            self.args = granted
            os.close(fd)
        self.python("assert os.listdir('/persist') == ['private']")
