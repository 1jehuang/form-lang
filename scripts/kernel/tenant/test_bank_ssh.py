"""Two real Jcode workers behind real OpenSSH, one key and one endpoint each.

sshd runs in inetd mode on a private pipe, so nothing listens on a network. The
forced command is bound to the key. A's connection is killed after a synced
append and before its reply, then A renews with the same key while B keeps its
first connection. Synthetic data only. This is not the production broker: it
issues no grants and starts no cloud task.
"""

import os
from pathlib import Path
import shlex
import socket
import subprocess
import sys
import tempfile
import threading
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
from pair import Pair, receive
from test_bank_canary import topology
from test_bank_reopen import held
from test_bank_restart import identify
from test_bank_volume import settle
from test_bank_worker import RUNTIME, contract, program

WORK = '/persist/project'
SSHD = '/usr/sbin/sshd'
COMMAND = 'jcode-sandbox-worker-v1'


class Account:
    """One lease. The first connection takes both pipe ends, any other gets none."""

    def __init__(self, path):
        self.path, self.end, self.lock = path, None, threading.Lock()
        self.listener = socket.socket(socket.AF_UNIX)
        self.listener.bind(str(path))
        self.listener.listen()
        threading.Thread(target=self.serve, daemon=True).start()

    def offer(self, end):
        with self.lock:
            assert self.end is None
            self.end = end

    def serve(self):
        while True:
            link, _ = self.listener.accept()
            with link, self.lock:
                end, self.end = self.end, None
                if end is None:
                    link.send(b'n')
                else:
                    socket.send_fds(link, [b'y'], [end.stdin.fileno(), end.stdout.fileno()])
                    # The relay now holds the only host copies.
                    end.stdin.close()
                    end.stdout.close()


class Service:
    def __init__(self, root):
        self.root = root
        self.accounts = [Account(root / name) for name in 'ab']
        relay = Path(__file__).resolve().with_name('relay.py')
        lines = []
        for name in 'host', 'ka', 'kb', 'stranger':
            subprocess.run(['ssh-keygen', '-q', '-t', 'ed25519', '-N', '', '-C', '', '-f', root / f'{name}.key'], check=True)
        for name in 'ab':
            command = shlex.join([sys.executable, '-IBS', str(relay), str(root / name)])
            assert '"' not in command
            lines.append(f'restrict,command="{command}" ' + (root / f'k{name}.key.pub').read_text())
        (root / 'keys').write_text(''.join(lines))
        (root / 'known').write_text('worker ' + (root / 'host.key.pub').read_text())
        (root / 'sshd').write_text(f'''HostKey {root}/host.key
HostKeyAlgorithms ssh-ed25519
PidFile none
LogLevel QUIET
PermitRootLogin no
UsePAM no
AuthenticationMethods publickey
PubkeyAcceptedAlgorithms ssh-ed25519
AuthorizedKeysFile {root}/keys
StrictModes yes
PasswordAuthentication no
KbdInteractiveAuthentication no
DisableForwarding yes
PermitTTY no
PermitUserEnvironment no
PermitUserRC no
UseDNS no
MaxAuthTries 3
MaxSessions 1
LoginGraceTime 15
ClientAliveInterval 15
ClientAliveCountMax 2
''')
        subprocess.run([SSHD, '-t', '-f', root / 'sshd'], check=True)

    def ssh(self, key, command=COMMAND):
        # -F none and an empty agent: never read this machine's own SSH identity.
        return subprocess.Popen(
            ['/usr/bin/ssh', '-F', 'none', '-T', '-i', self.root / f'{key}.key',
             '-o', 'IdentitiesOnly=yes', '-o', 'IdentityAgent=none', '-o', 'BatchMode=yes',
             '-o', 'StrictHostKeyChecking=yes', '-o', f'UserKnownHostsFile={self.root}/known',
             '-o', 'GlobalKnownHostsFile=none', '-o', 'HostKeyAlias=worker', '-o', 'LogLevel=QUIET',
             '-o', f'ProxyCommand={SSHD} -i -f {self.root}/sshd', 'worker', command],
            stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, bufsize=0,
            env={'PATH': '/usr/bin:/bin'})

    def refused(self, key, code, command=COMMAND):
        with self.ssh(key, command) as p:
            try:
                out, _ = p.communicate(b'', 30)
            finally:
                p.kill()
        assert (p.returncode, out) == (code, b''), (key, command, p.returncode, out)


def exercise(launcher, portable, suite, own):
    begin = time.monotonic()
    live = []
    with tempfile.TemporaryDirectory(dir=os.environ['JCODE_SCRATCH_DIR']) as tmp, program(portable) as args:
        root = Path(tmp)
        svc = Service(root)
        dirs = [root / f'home-{name}' for name in 'ab']
        spare = root / 'spare'
        for path in (*dirs, spare):
            path.mkdir(mode=0o700)
        mine, other, me, peer = dirs[own], dirs[1 - own], svc.accounts[own], svc.accounts[1 - own]
        k, j = ('ka', 'kb') if own == 0 else ('kb', 'ka')
        secret = [''.join(os.urandom(64).hex() + '\n' for _ in range(64)) for _ in dirs]
        base = ['--elf', '/usr/bin/sync', '/usr/bin/sync', *args]

        def start(*order):
            return Pair(launcher, [x for d in order for x in ('--volume', d)] + base)

        def connect(key):
            p = svc.ssh(key)
            live.append(p)
            w = suite.Worker(p, timeout=60)
            w.probe()
            return p, w

        try:
            with start(*dirs) as old:
                me.offer((old.a, old.b)[own])
                peer.offer((old.a, old.b)[1 - own])
                svc.refused('stranger', 255)
                svc.refused(k, 126, 'sh')
                svc.refused(k, 126, COMMAND + ' ' + 'ab'[1 - own])
                (pa, a), (pb, b) = connect(k), connect(j)
                # One live connection per account, and refusing another disturbs neither.
                svc.refused(k, 75)
                svc.refused(j, 75)
                for w, value in (a, secret[own]), (b, secret[1 - own]):
                    w.call('write', file_path=WORK + '/notes.txt', content=value)
                a.read(WORK + '/notes.txt', secret[own])
                b.read(WORK + '/notes.txt', secret[1 - own])
                tag = identify(b, 1, RUNTIME)
                child = topology(old.pid)
                a.start('bash', command=f'cd {WORK} && printf "once\\n" >>ledger && sync ledger && sleep 30')
                for _ in range(100):
                    got = a.receive(a.hook(f'test -e {WORK}/ledger && cat {WORK}/ledger; true'), 'hook_result')
                    if got['outcome']['stdout'] == 'once\n':
                        break
                    time.sleep(.05)
                else:
                    raise AssertionError('append was never seen')
                lost = time.monotonic()
                pa.kill()
                assert not receive(pa.stdout, 1, 30), 'reply after the connection was lost'
                settle(mine)
                lost = time.monotonic() - lost
                assert held(other), 'peer volume released'
                svc.refused(k, 75)  # A retired worker is not offered again.
                identify(b, 1, RUNTIME, tag)

                with start(mine, spare) as new:
                    me.offer(new.a)
                    pn, fresh = connect(k)
                    identify(fresh, 1, RUNTIME)
                    fresh.read(WORK + '/notes.txt', secret[own])
                    fresh.read(WORK + '/ledger', 'once\n')
                    fresh.call('write', file_path=WORK + '/after.txt', content='renewed\n')
                    identify(b, 1, RUNTIME, tag)
                    b.read(WORK + '/notes.txt', secret[1 - own])
                    assert b.call('bash', command=f'test ! -e {WORK}/ledger && printf empty').strip() == 'empty'
                    assert topology(old.pid) == child
                    new.b.stdin.close()
                    pn.stdin.close()
                    assert pn.wait(30) == 0
                    assert new.wait(30) == 0, 'renewed worker did not commit'
                settle(mine)
                identify(b, 1, RUNTIME, tag)
                pb.stdin.close()
                assert pb.wait(30) == 0
                code = old.wait(30)
            settle(*dirs)
            for path, yes, no in (mine, secret[own], secret[1 - own]), (other, secret[1 - own], secret[own]):
                data = (path / 'form.volume').read_bytes()
                assert yes.encode() in data and no.encode() not in data, 'peer bytes in volume'
        finally:
            for p in live:
                p.kill()
                p.wait()
    print(f'PASS: worker {"AB"[own]} renewed over SSH, append kept once, peer connection unchanged, '
          f'release after loss {lost:.2f}s, old launch exit {code} ({time.monotonic() - begin:.1f}s)', flush=True)


if __name__ == '__main__':
    if not __debug__ or len(sys.argv) != 4:
        raise SystemExit('usage: python3 -IBS test_bank_ssh.py FORM-KERNEL JCODE WORKER_PROTOCOL.PY')
    for bank in 0, 1:
        exercise(*sys.argv[1:3], contract(sys.argv[3]), bank)
