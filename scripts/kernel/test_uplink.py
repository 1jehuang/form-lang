"""Run with python3 -B scripts/kernel/test_uplink.py after the admitted KVM build."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import socket
import subprocess
import unittest

import test_machine


class Uplink(unittest.TestCase):
    # Share the build's actual repinning and isolated application fixtures,
    # without inheriting the entire application suite.
    setUp = test_machine.FormApplications.setUp
    _valid_frame = test_machine.FormApplications._valid_frame
    _assert_repinned_rejected = test_machine.FormApplications._assert_repinned_rejected
    _check_flows = test_machine.FormApplications._check_flows
    elf = test_machine.FormApplications.elf
    data = test_machine.FormApplications.data
    launch = test_machine.FormApplications.launch

    def test_routes(self):
        self._check_flows('Loop', [
            (b'loopCall_input', b'if ip != LOOP_IP goto external', b'if ip == LOOP_IP goto external'),
            (b'uplinkDial', b'devIO 16 ip port', b'devIO 16 ip 80'),
            (b'uplinkDial', b'store64 s h 152', b'store64 s h 128'),
            (b'loopClose_drain', b'devIO 21 p', b'devIO 20 p'),
        ])
        self._check_flows('Flow', [
            (b'uplinkIO', b'if n <= 16384', b'if n <= 16385'),
            (b'uplinkIO', b'devIO 17 h 0 n tmp', b'devIO 17 h 0 n buf'),
            (b'uplinkIO', b'op = 22', b'op = 18'),
            (b'uplinkIO', b'kCopy buf tmp rc', b'kCopy buf tmp n'),
            (b'flowCall_lookup', b'if rc != peer goto mismatch', b'if rc == peer goto mismatch'),
            (b'flowCall_lookup', b'devIO 20 peer bits', b'devIO 20 peer 0'),
            (b'flowReady', b'devIO 19 x', b'devIO 18 x'),
            (b'flowTransfer_result', b'if rc == 0xfffffffffffffff5 goto block',
             b'if rc == 0xfffffffffffffff4 goto block'),
        ])

    def test_permission_law(self):
        baseline = self._valid_frame('Flow')
        # Even a synchronized change in the exact plan must not admit an
        # inverted user permission check.
        for source, old, new in (
            ('Flow', 'mode = 1 - writing', 'mode = writing'),
            ('StreamFlow', 'userOk buf n (sat (lit 0x1) writing)', 'userOk buf n writing'),
        ):
            path = self.cwd / (source + '.form')
            text = path.read_text()
            self.assertIn(old, text)
            path.write_text(text.replace(old, new, 1))
        self._assert_repinned_rejected(baseline, b'UplinkFaultChecked')

    def python(self, port, code):
        exe = '/usr/bin/python3'
        lib = Path(subprocess.check_output([exe, '-IBS', '-c',
                   'import sysconfig; print(sysconfig.get_path("stdlib"))'],
                   stdin=subprocess.DEVNULL, text=True, timeout=5,
                   env={'PATH': '/usr/bin:/bin'}).strip())
        self.assertEqual(lib.parent, Path('/usr/lib'))
        self.elf(exe)
        for package in ('.', 'encodings', 'collections', 're'):
            for source in sorted((lib / package).glob('*.py')):
                self.data(source)
        for ext in sorted((lib / 'lib-dynload').glob('*.so')):
            if ext.name.split('.')[0] in {'_socket', 'math', 'select', '_struct', 'fcntl'}:
                self.elf(ext)
        prefix = f'import errno, os, select, socket\npeer = ("127.0.0.2", {port})\n'
        out = self.launch(exe, '-IBSu', '-c', prefix + code + '\nprint("TCP PASS")')
        self.assertEqual(out.splitlines(), ['Form Kernel: x86_64', 'TCP PASS'])

    def test_default_deny_and_loopback(self):
        self.python(443, '''
with socket.socket() as client, socket.socket() as listener:
    client.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
    assert client.connect_ex(peer) == errno.ENETUNREACH
    listener.bind(('127.0.0.1', 0))
    listener.listen(1)
    client.connect(listener.getsockname())
    conn, addr = listener.accept()
    with conn:
        assert client.getpeername() == listener.getsockname()
        conn.sendall(b'abc')
        assert client.recv(5, socket.MSG_WAITALL | socket.MSG_DONTWAIT) == b'abc'
        conn.sendall(b'xyz')
        conn.shutdown(socket.SHUT_WR)
        assert client.recv(5, socket.MSG_WAITALL) == b'xyz'
''')

    def test_checkpoint_does_not_restore_grants(self):
        # A two-CPU job fetches binary data in a second process. The next
        # job gets the same volume but neither its network nor its task grant.
        volume = self.cwd / 'volume'
        volume.mkdir(mode=0o700)
        base = [*self.args, '--volume', volume]

        def serve(listener):
            conn, _ = listener.accept()
            with conn:
                conn.settimeout(10)
                conn.sendall(bytes(range(256)) * 131)

        with socket.socket() as listener, ThreadPoolExecutor(1) as pool:
            listener.bind(('127.0.0.2', 0))
            listener.listen(1)
            listener.settimeout(15)
            port = listener.getsockname()[1]
            server = pool.submit(serve, listener)
            self.args = [*base, '--cpus', '2', '--tasks', '2', '--allow-tcp', f'127.0.0.2:{port}']
            self.python(port, '''
pid = os.fork()
if not pid:
    with socket.socket() as client, open('/tmp/blob', 'wb') as output:
        client.connect(peer)
        while True:
            part = client.recv(32768)
            if not part:
                break
            output.write(part)
    # The checkpoint volume is a separate mount. A failed cross-mount
    # rename must neither consume the download nor publish a partial file.
    try:
        os.rename('/tmp/blob', '/persist/blob')
    except OSError as error:
        assert error.errno == errno.EXDEV
    else:
        raise AssertionError('rename crossed the volume boundary')
    assert not os.path.exists('/persist/blob')
    with open('/tmp/blob', 'rb') as source, open('/persist/blob.part', 'xb') as output:
        data = source.read()
        assert data == bytes(range(256)) * 131
        output.write(data)
    os.rename('/persist/blob.part', '/persist/blob')
    os._exit(0)
assert os.waitpid(pid, 0) == (pid, 0)
assert os.path.getsize('/persist/blob') == 256 * 131
''')
            server.result(timeout=15)
            self.args = [*base, '--tasks', '1']
            self.python(port, '''
assert not os.path.exists('/persist/blob.part')
with open('/persist/blob', 'rb') as saved:
    assert saved.read() == bytes(range(256)) * 131
with socket.socket() as client:
    assert client.connect_ex(peer) == errno.ENETUNREACH
try:
    os.fork()
except BlockingIOError as error:
    assert error.errno == errno.EAGAIN
else:
    raise AssertionError('task grant crossed a job boundary')
''')

    def test_exact_grant(self):
        payload = bytes(range(256)) * 137

        def echo(listener):
            conn, _ = listener.accept()
            with conn:
                conn.settimeout(12)
                data = bytearray()
                while len(data) <= len(payload):
                    chunk = conn.recv(8192)
                    if not chunk:
                        break
                    data.extend(chunk)
                self.assertEqual(data, payload)
                conn.sendall(b'!' + data)

        with socket.socket() as listener, ThreadPoolExecutor(1) as pool:
            listener.bind(('127.0.0.2', 0))
            listener.listen(1)
            listener.settimeout(20)
            port = listener.getsockname()[1]
            self.args.extend(['--allow-tcp', f'127.0.0.2:{port}'])
            server = pool.submit(echo, listener)
            self.python(port, '''
other = (peer[0], peer[1] % 65535 + 1)
with socket.socket() as client:
    assert client.connect_ex(other) == errno.ENETUNREACH
    client.setblocking(False)
    assert client.connect_ex(peer) == errno.EINPROGRESS
    assert select.select([], [client], [], 3)[1] == [client]
    assert client.getsockopt(socket.SOL_SOCKET, socket.SO_ERROR) == 0
    client.setsockopt(socket.SOL_SOCKET, socket.SO_KEEPALIVE, 1)
    assert client.getpeername() == peer
    try:
        client.recv(1)
    except BlockingIOError:
        pass
    else:
        raise AssertionError('unexpected data')
    client.setblocking(True)
    for wrong in (other, ('127.0.0.1', peer[1])):
        try:
            client.sendto(b'no', wrong)
        except OSError as exc:
            assert exc.errno == errno.EISCONN
        else:
            raise AssertionError('destination mismatch')
    data = bytes(range(256)) * 137
    assert os.write(client.fileno(), data[:1]) == 1
    client.sendall(data[1:])
    client.shutdown(socket.SHUT_WR)
    assert select.select([client], [], [], 5)[0] == [client]
    assert client.recv(1, socket.MSG_PEEK) == b'!'
    assert client.recvfrom(1) == (b'!', peer)
    got = bytearray()
    while True:
        chunk = os.read(client.fileno(), 65536)
        if not chunk:
            break
        got.extend(chunk)
    assert got == data
''')
            server.result(timeout=15)


if __name__ == '__main__':
    unittest.main()
