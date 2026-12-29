"""Offline tests: mock the public lookup and use only a loopback TLS fixture."""
from concurrent.futures import ThreadPoolExecutor
from contextlib import redirect_stderr, redirect_stdout
from io import StringIO
import os
from pathlib import Path
import socket
import ssl
from subprocess import CompletedProcess, DEVNULL, PIPE, TimeoutExpired
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import https_guest as guest


URL = 'https://example.com/'
IP = '1.2.3.4'  # Synthetic argv only. Never contacted.
LOOKUP = b'1.2.3.4  STREAM example.com\n1.2.3.5 DGRAM\n'
ROUTE = b'[{"dev":"wlan0","gateway":"fixture"}]'


def result(data, status=0):
    return CompletedProcess([], status, stdout=data)


class Policy(unittest.TestCase):
    def cli(self, args):
        out, err = StringIO(), StringIO()
        with redirect_stdout(out), redirect_stderr(err):
            return guest.main(args), out.getvalue(), err.getvalue()

    @patch.object(guest, 'run')
    def test_reject_before_lookup(self, run):
        self.assertEqual(guest.hostname('https://a-b.c2.example.com'), 'a-b.c2.example.com')
        for arg in ('http://example.com/', 'file:///etc/passwd', '--config', URL + 'a',
                    URL + '?x', URL + '#x', URL + '\r\n', URL + '\x1b[2J',
                    URL + '/evil', 'https://EXAMPLE.COM', 'https://127.0.0.2',
                    'https://[::1]', 'https://2130706433', 'https://0x7f.0x01',
                    'https://u:p@example.com', 'https://example.com:443/',
                    'https://example.com\\@bad.com', 'https://example.com%00',
                    'https://{a,b}.com', 'https://a..com', 'https://a.com.',
                    'https://-a.com', 'https://a-.com', 'https://a_b.com',
                    'https://é.com', 'https://xn--9ca.com', 'https://localhost',
                    'https://a.local', 'https://b.localhost', 'https://home.arpa',
                    'https://' + 'a' * 64 + '.com', 'https://' + 'a.' * 126 + 'com'):
            with self.subTest(arg=arg):
                status, out, err = self.cli([arg])
                self.assertEqual((status, out), (1, ''))
                self.assertNotIn('\x1b', err)
        self.assertEqual(self.cli([URL, '--insecure'])[0], 2)
        run.assert_not_called()

    def test_reject_nonpublic_or_mixed_answers(self):
        for addr in ('0.1.2.3', '10.0.0.1', '100.64.0.1', '127.0.0.2', '169.254.169.254',
                     '172.16.0.1', '192.0.0.9', '192.0.2.1', '192.88.99.1', '192.168.0.1',
                     '198.18.0.1', '198.51.100.1', '203.0.113.1', '224.0.0.1',
                     '240.1.2.3', '255.255.255.255', '::1', '1.02.3.4', 'bad\x1b'):
            answer = result(LOOKUP + addr.encode() + b' STREAM\n')
            with self.subTest(addr=addr), patch.object(guest, 'run', return_value=answer) as run:
                self.assertEqual(self.cli([URL])[:2], (1, ''))
                self.assertEqual(run.call_count, 1)

    def test_failed_lookup_and_routes_stop_before_kvm(self):
        for steps in ([result(b'')], [result(LOOKUP, 2)], [TimeoutExpired([], 6)],
                      [result(LOOKUP), result(b'[]')], [result(LOOKUP), result(ROUTE, 1)],
                      [result(LOOKUP), result(b'[{"dev":"lo","gateway":"fixture"}]')],
                      [result(LOOKUP), result(b'[{"dev":"wlan0","type":"local"}]')],
                      [result(LOOKUP), result(b'[{"dev":"wlan0"}]')]):
            with self.subTest(steps=steps), patch.object(guest, 'run', side_effect=steps):
                self.assertEqual(self.cli([URL])[:2], (1, ''))

    @patch('subprocess.run')
    def test_one_pin_and_clean_guest(self, run):
        data = b'ok\n\x1b\r\x00\x9b\xff'
        run.side_effect = [result(LOOKUP), result(ROUTE),
                           result(data + b'\n200 0 0 1.2.3.4 443 8'), result(ROUTE)]
        status, out, err = self.cli([URL])
        self.assertEqual((status, out), (0, 'ok\n\\x1b\\x0d\\x00\\x9b\\xff\n'))
        self.assertIn('HTTP 200, TLS verified, 8 bytes', err)
        self.assertIn('wlan0 before and after', err)
        self.assertNotIn(IP, err)
        dns, before, launch, after = run.call_args_list
        self.assertEqual(dns.args[0], ['/usr/bin/getent', 'ahostsv4', 'example.com.'])
        self.assertEqual(before, after)
        self.assertEqual(before.args[0][-5:], [IP, 'ipproto', 'tcp', 'dport', '443'])
        for call in run.call_args_list:
            self.assertEqual(call.kwargs['env'], {'PATH': '/usr/bin:/bin', 'LANG': 'C'})
            self.assertEqual(call.kwargs['cwd'], '/')
            self.assertEqual(call.kwargs['stdin'], DEVNULL)
            self.assertEqual(call.kwargs['stdout'], PIPE)
            self.assertEqual(call.kwargs['stderr'], DEVNULL)
            self.assertLessEqual(call.kwargs['timeout'], 20)
        cmd = launch.args[0]
        i = cmd.index('--')
        self.assertEqual(cmd[:i], [guest.KERNEL, '--kvm', '--cpus', '1', '--tasks', '1',
                                    '--memory', '256', '--wall-ms', '16000', '--output-bytes',
                                    str(guest.LIMIT + 128), '--allow-tcp', IP + ':443',
                                    '--file', guest.CA, guest.CA])
        self.assertEqual(cmd[i+1:i+3], ['/usr/bin/curl', '-q'])
        self.assertEqual(cmd[-2:], ['--url', URL])
        for flag, value in [('--resolve', 'example.com:443:' + IP), ('--cacert', guest.CA),
                            ('--max-filesize', str(guest.LIMIT)), ('--proto', '=https'),
                            ('--max-redirs', '0'), ('--proxy', ''), ('--noproxy', '*')]:
            self.assertEqual(cmd.count(flag), 1)
            self.assertEqual(cmd[cmd.index(flag) + 1], value)
        for flag in ('--insecure', '-k', '--location', '-L', '--header', '--cookie', '--config',
                     '--user', '--netrc', '--upload-file', '--data', '--retry'):
            self.assertNotIn(flag, cmd)

    @patch.object(guest, 'run')
    def test_no_wlan_claim_if_route_changed(self, run):
        other = ROUTE.replace(b'wlan0', b'other-device')
        run.side_effect = [result(LOOKUP), result(ROUTE),
                           result(b'\n204 0 0 1.2.3.4 443 0'), result(other)]
        status, _, err = self.cli([URL])
        self.assertEqual(status, 0)
        self.assertNotIn('wlan0', err)
        self.assertNotIn('other-device', err)

    def test_bad_or_partial_reply_is_not_displayed(self):
        good = b'200 0 0 1.2.3.4 443 1'
        for status in (22, 28, 60, 63, 124, 126):
            with self.assertRaises(guest.Refused):
                guest.response(result(b'X\n' + good, status), IP)
        for report in (b'', b'301' + good[3:], b'404' + good[3:], good + b'\x1b',
                       b'200 1 0 1.2.3.4 443 1', b'200 0 1 1.2.3.4 443 1',
                       b'200 0 0 1.2.3.5 443 1', b'200 0 0 1.2.3.4 80 1', good[:-1] + b'2'):
            with self.assertRaises(guest.Refused):
                guest.response(result(b'X\n' + report), IP)
        for n in (0, guest.LIMIT, guest.LIMIT + 1):
            body = b'X' * n
            reply = result(body + b'\n' + good[:-1] + str(n).encode())
            if n <= guest.LIMIT:
                self.assertEqual(guest.response(reply, IP), (200, body))
            else:
                with self.assertRaises(guest.Refused):
                    guest.response(reply, IP)


class LoopbackTLS(unittest.TestCase):
    def test_guest_certificate_and_hostname_checks(self):
        if not (os.access('/dev/kvm', os.R_OK | os.W_OK) and guest.KERNEL.is_file()):
            self.skipTest('requires KVM and the checked form-kernel build')
        with TemporaryDirectory() as directory:
            key, cert = Path(directory) / 'key', Path(directory) / 'cert'
            generated = guest.run(['/usr/bin/openssl', 'req', '-x509', '-newkey', 'ec',
                                   '-pkeyopt', 'ec_paramgen_curve:prime256v1', '-noenc',
                                   '-keyout', key, '-out', cert, '-days', '1',
                                   '-subj', '/CN=fixture.test', '-addext',
                                   'subjectAltName=DNS:fixture.test'], 5)
            self.assertEqual(generated.returncode, 0)
            context = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER)
            context.load_cert_chain(cert, key)
            for host, anchor, status in [('fixture.test', cert, 0), ('wrong.test', cert, 60),
                                         ('fixture.test', guest.CA, 60)]:
                with self.subTest(host=host, status=status):
                    self.exchange(context, host, anchor, status)

    def exchange(self, context, host, anchor, status):
        def serve():
            conn, _ = listener.accept()
            with conn:
                conn.settimeout(5)
                request = b''
                try:
                    with context.wrap_socket(conn, server_side=True) as tls:
                        while b'\r\n\r\n' not in request and len(request) < 4096:
                            part = tls.recv(4096 - len(request))
                            if not part:
                                break
                            request += part
                        if request:
                            tls.sendall(b'HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nok')
                except (ssl.SSLError, ConnectionError):
                    # The rejecting client can close before TLS tickets are sent.
                    pass
                return request

        # Test-only argv substitution, not a CLI switch or a public lookup.
        with socket.socket() as listener, ThreadPoolExecutor(1) as pool:
            listener.bind(('127.0.0.2', 0))
            listener.listen(1)
            listener.settimeout(5)
            port = listener.getsockname()[1]
            cmd = guest.command(host, '127.0.0.2')
            cmd[cmd.index('--file') + 2] = anchor  # Only the public certificate.
            cmd[cmd.index('--allow-tcp') + 1] = f'127.0.0.2:{port}'
            cmd[cmd.index('--resolve') + 1] = f'{host}:{port}:127.0.0.2'
            cmd[-1] = f'https://{host}:{port}/'
            server = pool.submit(serve)
            reply = guest.run(cmd, 20)
            self.assertEqual(reply.returncode, status)
            request = server.result(timeout=6)
            if status:
                self.assertEqual(request, b'')
            else:
                self.assertTrue(request.startswith(b'GET / HTTP/1.1\r\n'))
                self.assertIn(f'Host: {host}:{port}\r\n'.encode(), request)
                for header in (b'authorization:', b'cookie:', b'referer:'):
                    self.assertNotIn(header, request.lower())
                self.assertEqual(reply.stdout, f'ok\n200 0 0 127.0.0.2 {port} 2'.encode())


if __name__ == '__main__':
    unittest.main()
