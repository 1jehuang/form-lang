"""Exercise data-only packaging and rejection, never load the guest library."""
import os
from pathlib import Path
import tempfile
import unittest

if __package__:
    from . import arch_userspace, gtk_locale
else:
    import arch_userspace, gtk_locale


class Locale(unittest.TestCase):
    def test_english(self):
        path = arch_userspace._host('/usr/lib/libicudata.so.78')
        self.assertLessEqual(path.stat().st_size, arch_userspace.MAX_BYTES)
        source = path.read_bytes()
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            work = Path(tmp).resolve()
            for invalid in (source[:-1], bytes([source[0] ^ 1]) + source[1:]):
                with self.assertRaisesRegex(ValueError, 'distribution file'):
                    gtk_locale.english(work, invalid)
            output = gtk_locale.english(work, source)
            self.assertLessEqual(len(output), 7 << 20)
            for marker in (b'libicudata.so.78', b'icudt78_dat'):
                with self.subTest(marker=marker):
                    self.assertIn(marker, output)
                    (work / 'bad').write_bytes(output.replace(marker, b'X' + marker[1:]))
                    with self.assertRaises(ValueError):
                        gtk_locale._data(work, 'bad')


if __name__ == '__main__':
    unittest.main()
