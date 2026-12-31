"""Private playback tests. No host audio server, device, microphone or display."""
from contextlib import redirect_stderr
import fcntl
import io
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

import niri_audio as audio
import test_distro_boot as boot


def header(n, rows=0):
    return struct.pack('<HHI', audio.TAG, rows, n)


class Playback(unittest.TestCase):
    def test_grant_and_framing(self):
        with patch.object(subprocess, 'Popen') as start, audio.playback(False) as disabled:
            self.assertIsNone(disabled)
            start.assert_not_called()
        sink = io.BytesIO()
        for record, frames, dest in ((header(4), 1, disabled), (header(4), 0, sink),
                                     (header(4, 1), 1, sink), (header(0), 1, sink),
                                     (header(2), 1, sink), (header(audio.BLOCK + 4), 1, sink),
                                     (header(0xffffffff), 1, sink)):
            with self.assertRaises(ValueError):
                audio.consume(bytearray(record), frames, dest)
        # A header-like body is only samples. Never scan through for another header.
        pcm = header(0xffffffff) + b'\xff\xff\x00\x00'
        pending = bytearray(header(len(pcm)) + pcm[:-1])
        self.assertFalse(audio.consume(pending, 1, sink))
        self.assertEqual(sink.getvalue(), b'')
        pending.extend(pcm[-1:] + b'next')
        self.assertTrue(audio.consume(pending, 1, sink))
        self.assertEqual((sink.getvalue(), pending), (pcm, b'next'))

    def test_peak_and_backpressure(self):
        reader, writer = os.pipe()
        with os.fdopen(reader, 'rb', buffering=0) as source, os.fdopen(writer, 'wb', buffering=0) as pipe:
            os.set_blocking(reader, False)
            fcntl.fcntl(pipe, fcntl.F_SETPIPE_SZ, 4096)
            sink = audio._Player(pipe)
            self.assertFalse(os.get_blocking(writer))
            data = struct.pack('<4h', -32768, 32767, -16, 16) * (audio.BLOCK // 8)
            sink.write(data)
            sink.write(bytes(audio.BLOCK))  # no room for the whole record
            self.assertEqual(sink.dropped, 1)
            self.assertEqual(source.read(4096), struct.pack('<4h', -2048, 2047, -1, 1) * (audio.BLOCK // 8))
            sink.write(data[:4])
            self.assertEqual(source.read(4), struct.pack('<hh', -2048, 2047))
            source.close()
            sink.write(data)
            self.assertTrue(pipe.closed)
            sink.write(data)  # a departed player cannot derail the next display strip
            self.assertEqual(sink.dropped, 3)

    def test_rate_limit(self):
        reader, writer = os.pipe()
        with os.fdopen(reader, 'rb', buffering=0) as source, os.fdopen(writer, 'wb', buffering=0) as pipe, \
                patch.object(audio.time, 'monotonic_ns', return_value=0) as clock:
            sink = audio._Player(pipe)
            for _ in range(1000):
                sink.write(bytes(4))
            self.assertEqual(sink.dropped, 992)
            clock.return_value = 19_999_999
            sink.write(bytes(4))
            self.assertEqual(sink.dropped, 993)
            clock.return_value = 20_000_000
            sink.write(bytes(4))
            sink.write(bytes(4))
            self.assertEqual(sink.dropped, 994)
            pipe.close()
            self.assertEqual(source.read(), bytes(9 * 4))

    def test_stuck_child_shutdown(self):
        # Only the stand-in runs, even if assertion or setup fails.
        real_popen = subprocess.Popen
        children = []

        def launch(command, **kwargs):
            self.assertEqual(command, ('/usr/bin/pw-cat', '--playback', '--raw', '--rate=48000',
                                       '--channels=2', '--format=s16', '--channel-map=FL,FR',
                                       '--latency=20ms', '-'))
            self.assertFalse(kwargs.get('shell'))
            child = real_popen([sys.executable, '-IB', '-c', 'import time; time.sleep(10)'], **kwargs)
            children.append(child)
            return child

        with patch.object(subprocess, 'Popen', launch), redirect_stderr(io.StringIO()):
            with self.assertRaisesRegex(ValueError, 'bad data'), audio.playback(True) as sink:
                sink.write(bytes(audio.BLOCK))
                raise ValueError('bad data')
        self.assertTrue(sink.pipe.closed)
        self.assertLess(children[0].returncode, 0)

    def guest(self, work):
        (work / 'usr/bin').mkdir(parents=True)
        audio.stage(work, work, boot.ENV)
        return [boot.KERNEL, '--kvm', '--cpus', '1', '--memory', '512',
                '--ticks', '1000', '--wall-ms', '10000', '--output-bytes', '131072',
                '--elf', '/usr/bin/play', work / 'usr/bin/play', '--file', '/raw', work / 'raw']

    def test_guest_file_bounds(self):
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            work = Path(tmp).resolve()
            cmd = self.guest(work) + ['--', '/usr/bin/play', '/raw']
            # No listener. Only complete, in-range files get as far as connect.
            limit = 60 * 48000 * 4
            for size in (0, 3, 4, limit, limit + 4):
                with (work / 'raw').open('wb') as file:
                    file.truncate(size)
                result = subprocess.run(cmd, cwd=work, env=boot.ENV, input=b'', capture_output=True, timeout=15)
                self.assertEqual((result.returncode, result.stdout), (1, b''))
                self.assertIn(b'playback unavailable' if size in (4, limit) else b'expected a nonempty regular file',
                              result.stderr)

    def test_guest_transport(self):
        # Include the actual probe's audio code. The linker drops the unused X11
        # path. Only the disposable guest binds a socket and runs the sender.
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            work = Path(tmp).resolve()
            cmd = self.guest(work)
            src = Path(__file__).resolve().parent
            subprocess.run(['cc', '-O2', '-Wall', '-Wextra', '-Werror', '-DNIRI_AUDIO',
                            '-DWIDTH=1800', '-DHEIGHT=1125', '-ffunction-sections', '-Wl,--gc-sections',
                            '-I', src, '-x', 'c', '-', '-o', 'receiver'], cwd=work,
                           input=RECEIVER.encode(), env=dict(boot.ENV, TMPDIR=tmp), check=True, timeout=30)
            # More than the guest's eight packet queue, with a four-byte final packet.
            data = bytes(range(256)) * 240 + b'\x80\x00\x00\x80'
            (work / 'raw').write_bytes(data)
            result = subprocess.run([*cmd, '--elf', '/receiver', work / 'receiver', '--', '/receiver'],
                                    cwd=work, env=boot.ENV, input=b'', capture_output=True, timeout=15)
            self.assertEqual((result.returncode, result.stderr), (0, b''))
            pending, sink = bytearray(result.stdout), io.BytesIO()
            for _ in range(17):
                self.assertTrue(audio.consume(pending, 1, sink))
            self.assertFalse(pending)
            self.assertEqual(sink.getvalue(), data)


RECEIVER = r'''
#define main display_probe_main
#include "niri_desktop_probe.c"
#undef main
#include <sys/stat.h>
#include <sys/wait.h>

int main(void) {
    if (mkdir("/tmp", 0700) && errno != EEXIST) return 79;
    int fd = pcm_open();
    if (fd < 0) return 80;
    int bad = socket(AF_UNIX, SOCK_DGRAM | SOCK_NONBLOCK, 0);
    if (bad < 0 || connect(bad, (const struct sockaddr *)&pcm_address, sizeof pcm_address)) return 81;
    unsigned char data[PCM_BLOCK + 4] = {0};
    int lengths[] = {0, 1, 2, 3, sizeof data};
    for (unsigned i = 0; i < sizeof lengths / sizeof *lengths; ++i)
        if (write(bad, data, lengths[i]) != lengths[i] || !pcm_emit(fd)) return 82;
    close(bad);
    pid_t child = fork();
    if (!child) {
        close(fd);
        execl("/usr/bin/play", "play", "/raw", (char *)0);
        return 83;
    }
    if (child < 0) return 84;
    struct pollfd p = {fd, POLLIN, 0};
    for (int i = 0; i < 17; ++i)
        if (poll(&p, 1, 2000) != 1 || !pcm_emit(fd)) return 85;
    int status;
    return waitpid(child, &status, 0) == child && status == 0 ? 0 : 86;
}
'''


if __name__ == '__main__':
    unittest.main()
