"""Offline controls for host overlays, installed policy and kernel admission."""
import os
from pathlib import Path
import sys
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import build
import serve
import stage_host

ACCOUNT = 'a' * 64
DISK = 'vol-12345678901234567'


class Host(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(temp.cleanup)
        self.base = Path(temp.name)

    def sample(self, root=None):
        # Synthetic inventory with the real policy. No executable payloads.
        if root is None:
            root = self.base / 'release'
            root.mkdir()
        for name in serve.FILES:
            src = HERE / 'host' / name
            dst = root / name
            dst.write_bytes(src.read_bytes() if src.exists() else b'inert')
            dst.chmod(0o555 if name in serve.EXECUTABLE else 0o444)
        sums = root / 'SHA256SUMS'
        sums.write_text(''.join(f'{build.sha(p)}  {p.name}\n' for p in sorted(root.iterdir())))
        sums.chmod(0o444)
        root.chmod(0o555)
        return root, build.sha(sums)

    def test_publish_sealed_without_overwriting_a_racing_destination(self):
        def stage(_kernel, _cli, _monitor, target):
            self.assertEqual(target.parent, self.base)
            return self.sample(target)[1]

        out = self.base / 'published'
        with patch.object(build, 'stage', stage):
            pin = build.publish(None, None, None, out)
        serve.inventory(out, pin, os.geteuid())
        other = self.base / 'competing'

        def race(*args):
            other.mkdir()
            return stage(*args)

        with patch.object(build, 'stage', race), self.assertRaises(ValueError):
            build.publish(None, None, None, other)
        self.assertEqual(list(other.iterdir()), [])
        self.assertEqual(set(self.base.iterdir()), {out, other})

    def test_overlay_is_disabled_and_bound(self):
        release, pin = self.sample()
        base = self.base / 'overlay'
        stage_host.stage(release, pin, ACCOUNT, DISK, base)
        approval = base / serve.APPROVAL.relative_to('/')
        self.assertEqual(approval.read_bytes(), f'{ACCOUNT} {DISK} {pin}\n'.encode())
        with patch.object(serve, 'APPROVAL', approval):
            with self.assertRaises(ValueError):
                serve.enabled()
            gate = approval.with_name('drain')
            gate.unlink()
            serve.enabled()
            gate.symlink_to('absent')
            with self.assertRaises(ValueError):
                serve.enabled()
        with self.assertRaises(ValueError):
            stage_host.stage(release, pin, ACCOUNT, DISK, base)
        with self.assertRaises(ValueError):
            serve.verify_policy(release, 'vol-' + '0' * 17, base, os.geteuid())
        policy = base / serve.POLICY['sshd_config']
        policy.chmod(0o644)
        policy.write_bytes(b'changed')
        policy.chmod(0o444)
        with self.assertRaises(ValueError):
            serve.verify_policy(release, DISK, base, os.geteuid())

    def test_no_partial_or_unapproved_image(self):
        release, pin = self.sample()
        dest = self.base / 'unused'
        for args in [('0' * 64, ACCOUNT, DISK), (pin, ACCOUNT + '\n', DISK), (pin, ACCOUNT, '../disk')]:
            with self.assertRaises(ValueError):
                stage_host.stage(release, *args, dest)
            self.assertFalse(dest.exists())
        payload = release / 'jcode'
        payload.chmod(0o555)
        with self.assertRaises(ValueError):
            serve.inventory(release, pin, os.geteuid())
        payload.chmod(0o644)
        payload.write_bytes(b'other')
        payload.chmod(0o444)
        with self.assertRaises(ValueError):
            stage_host.stage(release, pin, ACCOUNT, DISK, dest)
        self.assertFalse(dest.exists())

    def test_slice_limits(self):
        settings = {'cpu.max': '200000 100000', 'pids.max': '256', 'memory.swap.max': '0',
                    'memory.max': str(3 << 30), 'memory.high': str(2560 << 20)}
        for key, value in settings.items():
            (self.base / key).write_text(value)
        serve.limits(self.base)
        for key, bad in [('cpu.max', '200001 100000'), ('pids.max', '257'), ('memory.swap.max', '1'),
                         ('memory.max', 'max'), ('memory.high', str(3 << 30))]:
            (self.base / key).write_text(bad)
            with self.assertRaises(ValueError):
                serve.limits(self.base)
            (self.base / key).write_text(settings[key])

    def test_only_whole_bound_volume_and_private_executable_tmpfs(self):
        # Synthetic sysfs and mountinfo. Real Nitro NVMe qualification is separate.
        rows = ['20 1 259:3 / /var/lib/form-sandbox ro,nosuid,nodev,noexec - ext4 /dev/nvme1n1 rw',
                '21 1 0:55 / /run/form-sandbox rw,nosuid,nodev - tmpfs tmpfs rw']
        def disk(path):
            return SimpleNamespace(st_dev=os.makedev(8, 1) if path == Path('/') else os.makedev(259, 3))
        def serial(path):
            self.assertEqual(path, Path('/sys/dev/block/259:3/device/serial'))
            return DISK.replace('-', '') + '\n'
        space = SimpleNamespace(f_flag=0, f_blocks=131072, f_frsize=4096)
        with patch.object(Path, 'stat', disk), patch.object(Path, 'read_text', serial), \
                patch('serve.os.statvfs', return_value=space):
            serve.mounts(rows, DISK)
            with self.assertRaises(ValueError):
                serve.mounts(rows, 'vol-' + '0' * 17)
            for bad in [rows[:1], rows * 2, [rows[0].replace('noexec', 'exec'), rows[1]],
                        [rows[0], rows[1].replace('rw,nosuid', 'rw,noexec,nosuid')],
                        [rows[0].replace(' / ', ' /subdir '), rows[1]]]:
                with self.assertRaises(ValueError):
                    serve.mounts(bad, DISK)
            space.f_blocks += 1
            with self.assertRaises(ValueError):
                serve.mounts(rows, DISK)


if __name__ == '__main__':
    unittest.main()
