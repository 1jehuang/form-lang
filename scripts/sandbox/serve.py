"""Forced SSH worker for a dedicated Form host. No user-selected paths or options."""
import base64
import hashlib
import os
from pathlib import Path
import re
import stat
import sys


RELEASE = Path('/opt/form-sandbox/release')
APPROVAL = Path('/etc/form-sandbox/host')
STORE = Path('/var/lib/form-sandbox')
SCRATCH = Path('/run/form-sandbox')
POLICY = {
    'formworker.slice': 'etc/systemd/system/formworker.slice',
    'form-sandbox.socket': 'etc/systemd/system/form-sandbox.socket',
    'form-sandbox@.service': 'etc/systemd/system/form-sandbox@.service',
    'workspace.mount.in': r'etc/systemd/system/var-lib-form\x2dsandbox.mount',
    'sshd_config': 'etc/ssh/form-sandbox.conf',
    'form-sandbox.conf': 'etc/tmpfiles.d/form-sandbox.conf',
}
EXECUTABLE = {'form-os', 'form-kernel', 'form-tenant', 'ssh-gate'}
FILES = EXECUTABLE | set(POLICY) | {'form-kernel.elf', 'form-kernel.host.model', 'form-kernel.host.work',
                      'form-kernel.work', 'form-kernel.model', 'form-fip', 'form-fip.work',
                      'form-fip.model', 'jcode', 'serve.py', 'volume.py', 'checkpoint.py', 'worker.py', 'form-sandbox'}


def check(ok):
    if not ok:
        raise ValueError('unavailable Form host')


def trusted(path):
    for entry in (path, *path.parents):
        info = entry.lstat()
        check(stat.S_ISDIR(info.st_mode) and info.st_uid == 0 and not info.st_mode & 0o022)


def regular(path, mode, owner=0):
    info = path.lstat()
    check(info.st_mode == stat.S_IFREG | mode and info.st_uid == owner and info.st_nlink == 1)


def inventory(root, pin, owner=0):
    info = root.lstat()
    check(info.st_mode == stat.S_IFDIR | 0o555 and info.st_uid == owner)
    check({item.name for item in root.iterdir()} == FILES | {'SHA256SUMS'})
    manifest = root / 'SHA256SUMS'
    regular(manifest, 0o444, owner)
    check(manifest.stat().st_size < 4096)
    lines = manifest.read_bytes()
    check(hashlib.sha256(lines).hexdigest() == pin)
    actual = []
    for name in sorted(FILES):
        item = root / name
        regular(item, 0o555 if name in EXECUTABLE else 0o444, owner)
        with item.open('rb') as src:
            actual.append(f'{hashlib.file_digest(src, "sha256").hexdigest()}  {name}\n')
    check(''.join(actual).encode() == lines)


def policy(root, volume):
    check(re.fullmatch(r'vol-[0-9a-f]{17}', volume))
    for source, target in POLICY.items():
        data = (root / source).read_bytes()
        if source == 'workspace.mount.in':
            check(data.count(b'@SERIAL@') == 1)
            data = data.replace(b'@SERIAL@', volume.replace('-', '').encode())
        yield target, data


def verify_policy(release, volume, base=Path('/'), owner=0):
    for name, expected in policy(release, volume):
        path = base / name
        if base == Path('/'):
            trusted(path.parent)
        regular(path, 0o444, owner)
        check(path.read_bytes() == expected)


def device_identity(path):
    # OpenSSH ExposeAuthInfo, not a key or identity from the command or stdin.
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
    with os.fdopen(fd, 'rb') as auth:
        info = os.fstat(fd)
        check(info.st_mode == stat.S_IFREG | 0o600 and info.st_uid == os.geteuid() and info.st_nlink == 1)
        match = re.fullmatch(rb'publickey (ssh-ed25519 ([A-Za-z0-9+/]{68}))\n', auth.read(512))
        check(match and base64.b64decode(match[2], validate=True).startswith(b'\0\0\0\x0bssh-ed25519\0\0\0\x20'))
        return hashlib.sha256(match[1]).hexdigest()


def limits(slice_dir):
    def setting(name):
        return (slice_dir / name).read_text().strip()
    cpu, period = map(int, setting('cpu.max').split())
    check(0 < cpu <= 2 * period and 0 < int(setting('pids.max')) <= 256)
    check(0 < int(setting('memory.high')) <= 2560 << 20)
    check(0 < int(setting('memory.max')) <= 3 << 30 and setting('memory.swap.max') == '0')


def mounts(rows, volume):
    def mount(path):
        row, = (row for row in rows if row.split()[4] == str(path))
        left, right = row.split(' - ')
        fields = left.split()
        check(fields[3] == '/')
        return fields[2], set(fields[5].split(',')), right.split()[0]
    dev, opts, fs = mount(STORE)
    check(fs == 'ext4' and {'nosuid', 'nodev', 'noexec'} <= opts)
    disk = STORE.stat().st_dev
    check(disk != Path('/').stat().st_dev and dev == f'{os.major(disk)}:{os.minor(disk)}')
    check((STORE / 'state').stat().st_dev == disk and not os.statvfs(STORE / 'state').f_flag & os.ST_RDONLY)
    # A whole, single-attach NVMe EBS filesystem, never a root-disk directory,
    # shared NFS access point, partition alias or unbound fallback.
    serial = (Path('/sys/dev/block') / dev / 'device/serial').read_text().strip()
    check(serial == volume.replace('-', ''))
    _, flags, kind = mount(SCRATCH)
    check(kind == 'tmpfs' and {'rw', 'nodev', 'nosuid'} <= flags and 'noexec' not in flags)
    space = os.statvfs(SCRATCH)
    check(0 < space.f_blocks * space.f_frsize <= 512 << 20)


def enabled():
    # Fail closed on a drain file (even a dangling symlink) or an unreadable directory.
    try:
        APPROVAL.with_name('drain').lstat()
    except FileNotFoundError:
        check(APPROVAL.parent.is_dir())
        return
    raise ValueError('draining')


def preflight():
    check(os.geteuid() == os.getegid() == 10001 and Path(__file__) == RELEASE / 'serve.py')
    trusted(RELEASE)
    trusted(APPROVAL.parent)
    trusted(STORE)
    enabled()
    regular(APPROVAL, 0o444)
    match = re.fullmatch(r'([0-9a-f]{64}) (vol-[0-9a-f]{17}) ([0-9a-f]{64})\n', APPROVAL.read_text())
    check(match)
    account, volume, pin = match.groups()
    check(re.fullmatch(r'0::/formworker[.]slice/form-sandbox@[^/\n]+[.]service\n',
                       Path('/proc/self/cgroup').read_text()))
    limits(Path('/sys/fs/cgroup/formworker.slice'))
    mounts(Path('/proc/self/mountinfo').read_text().splitlines(), volume)
    check(re.search(r'^NoNewPrivs:\s+1$', Path('/proc/self/status').read_text(), re.MULTILINE))
    check(os.access('/dev/kvm', os.R_OK | os.W_OK))
    inventory(RELEASE, pin)
    verify_policy(RELEASE, volume)
    return account


def dispatch(root, state, scratch, account, device, authorize):
    # The existing pinned stream monitor remains mandatory. Its only child peer
    # here is the controller. The portable Jcode ELF is guest data, not a host CLI.
    sys.path.insert(0, str(root))
    import worker
    worker.FORM = str(root / 'form-tenant')
    python = '/usr/bin/python3'
    args = [python, '-IBS', str(root / 'form-sandbox'), str(state), account, device, str(scratch)]
    return worker.run(python, args, {'PATH': '/usr/bin:/bin', 'LANG': 'C', 'TMPDIR': str(scratch)}, authorize)


def main():
    check(len(sys.argv) == 1 and os.environ['SSH_ORIGINAL_COMMAND'] == 'jcode-sandbox-worker-v1')
    identity = device_identity(os.environ['SSH_USER_AUTH'])
    os.environ.clear()
    os.umask(0o077)
    return dispatch(RELEASE, STORE / 'state', SCRATCH, preflight(), identity, enabled)


if __name__ == '__main__':
    try:
        sys.exit(main())
    except Exception:
        # Never expose key material, operator metadata or a traceback to SSH.
        sys.exit(126)
