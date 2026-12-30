"""Run the SSH handshake and forced command offline, never listen on a port.

ssh ProxyCommand -> sshd -i in an unprivileged user/PID/network namespace.
Use throwaway keys only. Replace EIC with a single absolute test-key file and
supply a fixture identity in place of the root-only EC2/systemd preflight.
"""
from contextlib import contextmanager
import hashlib
import os
from pathlib import Path
import shlex
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
HOST = HERE / 'host'
COMMAND = 'jcode-sandbox-worker-v1'
ACCOUNT = '5' * 64


def require(ok, label):
    if not ok:
        raise RuntimeError(label)


def verify_release(root, pin):
    import serve
    serve.inventory(root, pin, root.stat().st_uid)
    # The harness uses the local equivalents to prepare and audit volumes and
    # substitute only the privilege-dependent preflight. Never mix revisions.
    for name in ('serve.py', 'volume.py', 'checkpoint.py'):
        require((HERE / name).read_bytes() == (root / name).read_bytes(), 'fixture mismatch: ' + name)
    for name in (*serve.POLICY, 'ssh-gate'):
        require((HOST / name).read_bytes() == (root / name).read_bytes(), 'policy mismatch: ' + name)


def key(path):
    subprocess.run(['/usr/bin/ssh-keygen', '-q', '-t', 'ed25519', '-C', '', '-N', '', '-f', path], check=True)
    return path.with_suffix('.pub').read_text().strip()


def verify_config(directory):
    units = []
    for name in ('formworker.slice', 'form-sandbox.socket', 'form-sandbox@.service'):
        units.append(directory / name)
        shutil.copyfile(HOST / name, units[-1])
    mount = directory / r'var-lib-form\x2dsandbox.mount'
    mount.write_text((HOST / 'workspace.mount.in').read_text().replace('@SERIAL@', 'vol12345678901234567'))
    subprocess.run(['systemd-analyze', '--generators=no', 'verify', mount, *units], check=True)
    key(directory / 'host')
    config = directory / 'policy'
    config.write_text((HOST / 'sshd_config').read_text().replace('/etc/ssh/ssh_host_ed25519_key',
                                                               str(directory / 'host')))
    subprocess.run(['/usr/sbin/sshd', '-t', '-f', config], check=True)
    output = subprocess.check_output(['/usr/sbin/sshd', '-T', '-f', config, '-C',
                                      'user=jcode,host=localhost,addr=127.0.0.1'], text=True)
    effective = set(output.lower().splitlines())
    # OpenSSH 10.6 omits AuthorizedKeysFile when explicitly set to none.
    require('AuthorizedKeysFile none' in config.read_text().splitlines() and
            all(line == 'authorizedkeysfile none' for line in effective if line.startswith('authorizedkeysfile ')),
            'expected EIC-only authentication')
    for setting in ('usepam no', 'allowusers jcode', 'permitrootlogin no', 'maxsessions 1',
                    'pubkeyacceptedalgorithms ssh-ed25519', 'exposeauthinfo yes', 'permittty no',
                    'authenticationmethods publickey', 'disableforwarding yes',
                    'authorizedkeyscommanduser ec2-instance-connect', 'forcecommand ' + COMMAND):
        require(setting in effective, setting)
    print('PASS: systemd socket, mount, service and slice; sshd -t and effective forced policy')


class Fixture:
    def __init__(self, directory, release=None, account=ACCOUNT, state=None):
        self.directory = directory
        self.account = account
        self.release = release
        self.etc = etc = directory / 'etc'
        ssh = etc / 'ssh'
        ssh.mkdir(parents=True)
        (etc / 'form-sandbox').mkdir()
        # The host key and the test client's public key are the only SSH
        # material in the server namespace. No host account or network mount.
        host = key(ssh / 'ssh_host_ed25519_key')
        (directory / 'known').write_text('127.0.0.1 ' + host + '\n')
        public = key(directory / 'device')
        (ssh / 'authorized_keys').write_text('restrict ' + public + '\n')
        (etc / 'passwd').write_text('root:x:0:0:root:/:/bin/sh\nsshd:x:33:33:sshd:/:/bin/false\n'
            'jcode:x:10001:10001:jcode:/opt/form-sandbox/release:/opt/form-sandbox/release/ssh-gate\n')
        (etc / 'group').write_text('root:x:0:\nsshd:x:33:\njcode:x:10001:\n')
        (etc / 'nsswitch.conf').write_text('passwd: files\ngroup: files\nshadow: files\nhosts: files\n')
        (etc / 'hosts').write_text('127.0.0.1 localhost\n')
        source = ((release or HOST) / 'sshd_config').read_text().splitlines()
        (ssh / 'sshd_config').write_text('\n'.join(
            'AuthorizedKeysFile /etc/ssh/authorized_keys' if l.startswith('AuthorizedKeysFile ') else l
            for l in source if not l.startswith('AuthorizedKeysCommand')) + '\n')
        if not release:
            self.release = directory / 'gate'
            self.release.mkdir()
            shutil.copyfile(HOST / 'ssh-gate', self.release / 'ssh-gate')
            (self.release / 'ssh-gate').chmod(0o555)
            shutil.copyfile(HERE / 'serve.py', self.release / 'serve.py')
        self.fingerprint = hashlib.sha256(public.encode()).hexdigest()
        # The following file is a TEST ENTRYPOINT, not part of any release.
        entry = directory / 'entry.py'
        entry.write_text('''import os, runpy, sys
if __name__ != '__main__':
    # The controller imports the same drain check on each warm connection.
    enabled = runpy.run_path('/reviewed/serve.py')['enabled']
else:
    sys.path.insert(0, '/reviewed')
    import serve
    assert os.geteuid() == 10001 and os.environ['SSH_ORIGINAL_COMMAND']=='jcode-sandbox-worker-v1'
    assert serve.device_identity(os.environ['SSH_USER_AUTH']) == ''' + repr(self.fingerprint) + '\n' + (
            '    serve.preflight = lambda: ' + repr(account) + '\n    sys.exit(serve.main())\n' if release else
            '    print("synthetic device admitted")\n'))
        self.state = state or directory / 'state'
        if release:
            sys.path.insert(0, str(HERE))
            import volume
            if state is None:
                volume.initialize(self.state, account)
            else:
                volume.restore(self.state, account)
        else:
            self.state.mkdir(mode=0o700)

    def server(self, tmp):
        tmp.mkdir(mode=0o700)
        proxy = ['bwrap', '--unshare-all', '--die-with-parent', '--new-session', '--uid', '10001', '--gid', '10001',
                 '--clearenv', '--setenv', 'PATH', '/usr/bin:/bin', '--ro-bind', '/usr/bin', '/usr/bin',
                 '--ro-bind', '/usr/lib', '/usr/lib', '--symlink', 'lib', '/usr/lib64',
                 '--symlink', 'usr/bin', '/bin', '--symlink', 'usr/bin', '/sbin', '--symlink', 'bin', '/usr/sbin',
                 '--symlink', 'usr/lib', '/lib', '--symlink', 'usr/lib', '/lib64', '--proc', '/proc', '--dev', '/dev',
                 '--dir', '/run/sshd', '--dir', '/var/empty', '--ro-bind', self.etc, '/etc', '--tmpfs', '/tmp',
                 '--ro-bind', self.release, '/opt/form-sandbox/release', '--ro-bind', self.release, '/reviewed',
                 '--ro-bind', self.directory / 'entry.py', '/opt/form-sandbox/release/serve.py',
                 '--bind', self.state, '/var/lib/form-sandbox/state',
                 '--size', str(512 << 20), '--perms', '0700', '--tmpfs', '/run/form-sandbox']
        if (self.release / 'form-os').exists():
            proxy += ['--dev-bind', '/dev/kvm', '/dev/kvm']
        proxy += ['--chdir', '/', '--', '/usr/bin/sshd', '-i', '-e', '-f', '/etc/ssh/sshd_config']
        return proxy

    def command(self, tmp, original=COMMAND):
        d = self.directory
        line = shlex.join(list(map(str, self.server(tmp))))
        require('%' not in line and '\n' not in line, 'proxy path')
        return ['/usr/bin/ssh', '-F', '/dev/null', '-T', '-o', 'BatchMode=yes', '-o', 'IdentitiesOnly=yes',
                '-o', 'IdentityAgent=none', '-o', 'GlobalKnownHostsFile=/dev/null', '-o', 'StrictHostKeyChecking=yes',
                '-o', 'UserKnownHostsFile=' + str(d / 'known'), '-i', d / 'device',
                '-o', 'ProxyCommand=' + line, 'jcode@127.0.0.1', original]

    @contextmanager
    def channel(self, name, *, lost=False, refused=False):
        with subprocess.Popen(self.command(self.directory / name), bufsize=0,
                              env={'PATH': '/usr/bin:/bin', 'HOME': str(self.directory)},
                              stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE) as proc:
            try:
                yield proc
                if lost:
                    require(proc.wait(18) == -9, 'expected test client loss')
                elif refused:
                    # Keep input open: client EOF must not cause the refusal.
                    require(proc.wait(18) != 0 and not proc.stdout.read(1), 'request not refused')
                else:
                    proc.stdin.close()
                    require(proc.wait(18) == 0 and not proc.stdout.read(1), 'SSH worker shutdown failed')
            finally:
                if proc.poll() is None:
                    proc.kill()
                    proc.wait()
                if proc.returncode and not lost and not refused:
                    print(proc.stderr.read()[-512:], file=sys.stderr)


def main():
    os.umask(0o077)
    with tempfile.TemporaryDirectory(dir=os.environ.get('JCODE_SCRATCH_DIR')) as scratch:
        work = Path(scratch).resolve()
        verify_config(work)
        fixture = Fixture(work)
        with fixture.channel('transport') as proc:
            require(proc.stdout.readline() == b'synthetic device admitted\n', 'missing SSH authorization')
        refused = subprocess.run(fixture.command(work / 'other', 'not-the-worker'),
                                 env={'PATH': '/usr/bin:/bin', 'HOME': str(work)},
                                 capture_output=True, timeout=15, input=b'')
        require(refused.returncode == 126 and not refused.stdout, 'unexpected command accepted')
        print('PASS: real SSH over private pipes, exact forced command, authenticated device binding')


if __name__ == '__main__':
    main()
