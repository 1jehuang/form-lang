import unittest
from unittest.mock import patch
from pathlib import Path

if __package__:
    from . import arch_userspace as arch
else:
    import arch_userspace as arch


class ArchInput(unittest.TestCase):
    def test_standard_runpath(self):
        self.assertEqual(list(arch._dependencies('(RUNPATH) [/usr/lib]\n(NEEDED) [libx.so]')),
                         ['/usr/lib/libx.so'])

    def test_escape(self):
        for entry in ('(NEEDED) [../secret]', '(NEEDED) [/home/file]',
                      '(RUNPATH) [/usr/lib:]', '(RUNPATH) [:/usr/lib]',
                      '(RUNPATH) [/usr/lib:/tmp]', '(RUNPATH) [/usr/lib/../lib]',
                      '(RUNPATH) [$ORIGIN]', '(RPATH) [/usr/lib]',
                      '(RUNPATH) [/tmp]', '(RPATH) [/usr/lib/systemd:/tmp]',
                      'Requesting program interpreter: /tmp/ld]'):
            with self.assertRaises(ValueError):
                list(arch._dependencies(entry))
        with self.assertRaises(ValueError):
            arch._host('/usr/lib/../../home/file')

    @unittest.skipUnless(Path(arch.SYSTEMD).exists() and Path('/usr/bin/pacman').exists(), 'Arch host')
    def test_package_input(self):
        for limit in ('MAX_FILES', 'MAX_BYTES'):
            with patch.object(arch, limit, 0), self.assertRaisesRegex(ValueError, 'budget'):
                arch.files()
        data = arch.files()
        self.assertNotIn('/init', data)
        for guest in (*arch.ROOTS, arch.LOADER):
            self.assertEqual(data[guest], Path(guest).read_bytes())
        self.assertTrue(any(g.startswith(arch.PRIVATE + '/libsystemd-core-') for g in data))
        self.assertLessEqual(sum(map(len, data.values())), arch.MAX_BYTES)
        self.assertLessEqual(len(data), arch.MAX_FILES)
