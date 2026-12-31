"""Offline web-import checks. No real DNS, host display, volume or external TCP."""
import argparse
import os
from pathlib import Path
import select
import subprocess
import tempfile
from threading import Event
import time
import unittest
from unittest.mock import patch

import niri_web as web
from niri_web import https_guest as guest


URL = 'https://example.com/'
IP = '1.2.3.4'  # Synthetic replies only, never contacted.
FULL = bytes(range(256)) * 256


def reply(data, status=0):
    return subprocess.CompletedProcess([], status, data)


def finish(session):
    deadline = time.monotonic() + 5
    wire = bytearray()
    while time.monotonic() < deadline:
        queue = bytearray()
        session.pump(queue)
        if len(queue) > 4096 or len(queue) % 6:
            raise AssertionError('bad web event chunk')
        wire.extend(queue)
        if session.status.startswith(('Queued ', 'HTTPS failed')):
            return bytes(wire)
        time.sleep(.001)
    raise TimeoutError('no web result')


class Host(unittest.TestCase):
    @patch.object(guest, 'run')
    def test_explicit_only(self, run):
        disabled = web.Web(None)
        with disabled as session:
            self.assertIsNone(session)
            self.assertFalse(disabled.request())
        for bad in ('http://example.com', URL + 'path', 'https://user@example.com/',
                    'https://127.0.0.2/', URL + '?token'):
            with self.assertRaises(argparse.ArgumentTypeError):
                web.public_root(bad)
        with web.Web(web.public_root(URL)) as session:
            session.pump(bytearray())
            self.assertNotIn(URL, session.status)
        self.assertFalse(session.request())
        run.assert_not_called()

    def test_single_flight_and_backpressure(self):
        started, release = Event(), Event()

        def fetch(url, *, cancel):
            started.set()
            if not release.wait(3):
                raise TimeoutError
            return 200, FULL, True

        with patch.object(guest, 'fetch', side_effect=fetch) as mock, web.Web(URL) as session:
            self.assertTrue(session.request())
            self.assertTrue(started.wait(2))
            self.assertFalse(session.request())
            queue = bytearray()
            session.pump(queue)
            self.assertEqual(queue, b'')
            release.set()
            session._job.result(timeout=3)
            queue.extend(bytes(4096))
            session.pump(queue)
            self.assertEqual(queue, bytes(4096))
            self.assertFalse(session.request())
            wire = finish(session)
            self.assertEqual(wire, web._frame(FULL))
            self.assertEqual(set(wire[6:-6:6]), {7})
            mock.assert_called_once_with(URL, cancel=session._cancel)
        with self.assertRaises(ValueError):
            web._frame(FULL + b'x')

    @patch.object(guest, 'run')
    def test_no_partial_data_or_peer_disclosure(self, run):
        dns = reply(f'{IP}  STREAM example.com\n'.encode())
        route = reply(b'[{"dev":"wlan0","gateway":"fixture"}]')
        report = f'private\n200 0 0 {IP} 443 7'.encode()
        with web.Web(URL) as session:
            for response in (reply(report, 60), reply(report[:-1] + b'8'),
                             reply(report.replace(b'200', b'301')), reply(report)):
                run.side_effect = [dns, route, response, route]
                self.assertTrue(session.request())
                wire = finish(session)
                expected = web._frame(b'private') if response.stdout == report and not response.returncode else b''
                self.assertEqual(wire, expected)
                for private in (URL, IP, 'private'):
                    self.assertNotIn(private, session.status)
                cmd = run.call_args_list[-2].args[0]
                self.assertEqual(cmd, guest.command('example.com', IP))
                self.assertEqual(cmd.count('--allow-tcp'), 1)
                self.assertFalse({'--input-bytes', '--volume', '--stdin', '--initramfs'} & set(cmd))

    def test_cancel_and_timeout_reap(self):
        real_popen, children, started = subprocess.Popen, [], Event()

        def launch(*args, **kwargs):
            child = real_popen(*args, **kwargs)
            children.append(child)
            started.set()
            return child

        def sleep(url, *, cancel):
            return guest.run(['/usr/bin/sleep', '10'], 12, cancel=cancel)

        with patch.object(subprocess, 'Popen', side_effect=launch), patch.object(guest, 'fetch', sleep):
            with web.Web(URL) as session:
                session.request()
                self.assertTrue(started.wait(3))
            with self.assertRaises(guest.Refused):
                sleep(URL, cancel=session._cancel)
            with self.assertRaises(subprocess.TimeoutExpired):
                guest.run(['/usr/bin/sleep', '10'], .05, cancel=Event())
        self.assertEqual(len(children), 2)
        for child in children:
            self.assertLess(child.returncode, 0)
            with self.assertRaises(ChildProcessError):
                os.waitpid(child.pid, os.WNOHANG)


# Same Form private input endpoint and guest-only decoder as the desktop. Read
# back the file through a separate descriptor, never from the decoder buffer.
PROBE = r'''
#include <arpa/inet.h>
#include <stdint.h>
struct event { uint8_t kind, code; uint16_t x, y; };
#include "niri_web.h"

int main(int argc, char **argv) {
    const char *page = "/tmp/web.html";
    if (argc == 2) {
        page = "/tmp/original";
        int fd = open(page, O_WRONLY | O_EXCL | O_CREAT, 0600);
        if (fd < 0 || write(fd, "safe", 4) != 4 || close(fd) || symlink(page, argv[1])) return 21;
    }
    struct sockaddr_in addr = {.sin_family = AF_INET, .sin_port = htons(1),
                               .sin_addr.s_addr = htonl(0x7f000002)};
    int fd = socket(AF_INET, SOCK_STREAM, 0);
    if (fd < 0 || connect(fd, (struct sockaddr *)&addr, sizeof addr)) return 22;
    FILE *in = fdopen(fd, "rb");
    if (!in) return 23;
    struct event e;
    int status = 0;
    size_t n;
    while ((n = fread(&e, 1, sizeof e, in))) {
        if (n != sizeof e || !web_event(e)) { status = 65; break; }
    }
    if (ferror(in)) return 24;
    struct stat st;
    if (argc == 2 && (lstat(argv[1], &st) || !S_ISLNK(st.st_mode))) return 25;
    if (argc == 1 && (!lstat("/tmp/.niri-web.pending", &st) || errno != ENOENT)) return 26;
    fd = open(page, O_RDONLY | O_NOFOLLOW);
    if (fd < 0 || fstat(fd, &st) || !S_ISREG(st.st_mode) || (st.st_mode & 0777) != 0600) return 27;
    char buf[4096];
    ssize_t count;
    while ((count = read(fd, buf, sizeof buf)) > 0)
        if (write(1, buf, count) != count) return 28;
    return count ? 29 : status;
}
'''


class Receipt(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        if not (os.access('/dev/kvm', os.R_OK | os.W_OK) and guest.KERNEL.is_file()):
            raise unittest.SkipTest('requires KVM and the checked form-kernel build')
        tmp = cls.enterClassContext(tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')))
        cls.work = Path(tmp).resolve()
        cls.binary = cls.work / 'probe'
        cls.env = {'PATH': '/usr/bin:/bin', 'LANG': 'C', 'TMPDIR': str(cls.work)}
        subprocess.run(['cc', '-O2', '-Wall', '-Wextra', '-Werror', '-I', Path(__file__).resolve().parent,
                        '-x', 'c', '-', '-o', cls.binary, '-lz'], cwd=cls.work, env=cls.env,
                       input=PROBE.encode(), check=True, timeout=30)

    def receive(self, wire, expected, status=0, link=None):
        cmd = [guest.KERNEL, '--kvm', '--cpus', '1', '--memory', '256', '--wall-ms', '8000',
               '--input-bytes', str(len(wire)), '--output-bytes', '66000',
               '--elf', '/probe', self.binary, '--', '/probe']
        if link:
            cmd.append(link)
        read_fd, write_fd = os.pipe2(os.O_NONBLOCK)
        with os.fdopen(read_fd, 'rb', 0) as reader, os.fdopen(write_fd, 'wb', 0) as writer, \
                subprocess.Popen(cmd, cwd=self.work, env=self.env, stdin=reader,
                                 stdout=subprocess.PIPE, stderr=subprocess.PIPE) as child:
            reader.close()
            try:
                data = memoryview(wire)
                while data:
                    self.assertTrue(select.select([], [writer], [], 10)[1])
                    data = data[writer.write(data):]
                writer.close()
                out, err = child.communicate(timeout=10)
            finally:
                if child.poll() is None:
                    child.kill()
        self.assertEqual(child.returncode, status, err)
        self.assertEqual(err, b'web import not saved\n' if link else b'')
        self.assertEqual(out, expected)

    def test_exact_receipt_and_replacement(self):
        for body in (b'', b'a', b'\x1b\x00', b'\x01\xff\n', FULL):
            with self.subTest(length=len(body)), patch.object(guest, 'fetch', return_value=(200, body, True)), \
                    web.Web(URL) as session:
                session.request()
                self.receive(web._frame(b'old') + finish(session), body)

    def test_malformed_keeps_previous(self):
        old = web._frame(b'old')
        wire = web._frame(b'a')
        begin, data, end = wire[:6], wire[6:12], wire[12:]
        for bad in (data, end, begin + begin, web.CONTROL.pack(6, 0, guest.LIMIT + 1),
                    begin + end, begin + data + data, begin + web.DATA.pack(7, 2, b'a'),
                    begin + web.DATA.pack(7, 1, b'ab'), wire[:-1] + bytes([wire[-1] ^ 1])):
            with self.subTest(bad=bad):
                self.receive(old + bad, b'old', 65)
        self.receive(old + begin + data, b'old')  # Close before the commit record.

    def test_no_symlink_writes(self):
        for link in ('/tmp/web.html', '/tmp/.niri-web.pending'):
            with self.subTest(link=link):
                self.receive(web._frame(b'new'), b'safe', link=link)


if __name__ == '__main__':
    unittest.main()
