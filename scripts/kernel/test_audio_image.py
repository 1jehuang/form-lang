"""Round-trip synthetic signed PCM with the installed FLAC CLI, offline."""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

from test_distro_boot import ENV, KERNEL, archive, base_tree

PCM = bytes(range(256)) * 32
ENCODE = ('/usr/bin/flac -sw --force-raw-format --endian=little --sign=signed '
          '--channels=1 --bps=16 --sample-rate=44100 --no-padding -o sound.flac sound.raw')
JOB = f'''cd "$1"
export LC_ALL=C
{ENCODE}
/usr/bin/flac -t --totally-silent broken.flac && exit 90 || test "$?" = 1
exec /usr/bin/flac -dswc --force-raw-format --endian=little --sign=signed sound.flac
'''


def run_job(work, prefix, directory):
    return subprocess.run([*prefix, '/usr/bin/bash', '-ec', JOB, 'audio', directory],
                          cwd=work, env=ENV, input=b'', capture_output=True, timeout=60)


class AudioImage(unittest.TestCase):
    def control(self, work):
        (work / 'sound.raw').write_bytes(PCM)
        # Flip one bit in the final frame's CRC, not the container header.
        subprocess.run(ENCODE.split(), cwd=work, env=ENV, check=True)
        sound = work / 'sound.flac'
        encoded = sound.read_bytes()
        sound.unlink()
        broken = encoded[:-1] + bytes([encoded[-1] ^ 1])
        (work / 'broken.flac').write_bytes(broken)
        ref = run_job(work, [], work)
        self.assertEqual((ref.returncode, ref.stderr, ref.stdout), (0, b'', PCM))
        return broken

    def test_audio(self):
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            work = Path(tmp).resolve()
            broken = self.control(work)
            root = work / 'root'
            root.mkdir()
            base_tree(root, ('bash', 'flac'))
            (root / 'tmp/sound.raw').write_bytes(PCM)
            (root / 'tmp/broken.flac').write_bytes(broken)
            image = work / 'audio.cpio'
            archive(root, image)
            p = run_job(work, [KERNEL, '--kvm', '--memory', '512', '--initramfs', image, '--'], '/tmp')
            self.assertEqual((p.returncode, p.stderr, p.stdout), (0, b'', PCM))


if __name__ == '__main__':
    unittest.main()
