"""Arch PAM on Form KVM: fixed-identity PTY sessions and stock login."""
import os
from pathlib import Path
import re
import secrets
import shutil
import subprocess
import tempfile

from test_distro_boot import BANNER, ENV, KERNEL, LOADER, archive

CLIENT = Path(__file__).with_name('pam_session.c').resolve()
LIB = Path('/usr/lib')
BIN = Path('/usr/bin')
# A module must succeed before the observer can emit its PAM_TYPE. No tokens
# are passed to pam_exec. The base stack runs only the package-owned printenv.
PAM = '''auth requisite pam_unix.so
auth required pam_exec.so stdout /usr/bin/printenv PAM_TYPE
account requisite pam_unix.so
account required pam_exec.so stdout /usr/bin/printenv PAM_TYPE
session requisite pam_unix.so
session required pam_exec.so stdout /usr/bin/printenv PAM_TYPE
password required pam_deny.so
'''

# The supervisor lives *inside* the private image. Its entire input is a
# generated line piped by the test, never the host TTY, argv or environment.
# Hand over shell commands only after PAM opens.
SUPERVISE = r'''set -eu
export PATH=/usr/bin SHELL=/usr/bin/bash LC_ALL=C TERM=dumb
[[ $(/usr/bin/uname -v) == 'Form Kernel' ]] || exit 10
IFS= read -r password
command='exec /session'
if [[ $1 == stock ]]; then command='exec /usr/bin/login -H'; fi
coproc SESSION { exec /usr/bin/script -q -e -E never -c "$command" /dev/null; }
pid=$SESSION_PID
exec 3<&"${SESSION[0]}" 4>&"${SESSION[1]}"
transcript=''
expect() {
    local reply
    IFS= read -r -t 10 -N "${#1}" reply <&3 && [[ $reply == "$1" ]] || exit "$2"
    transcript+="$reply"
}
expect 'login: ' 11
printf 'fixture\n' >&4
if [[ $1 != uid && $1 != gid ]]; then
    expect 'Password: ' 12
    printf '%s\n' "$password" >&4
fi
unset password
if [[ $1 == session || $1 == close || $1 == stock ]]; then
    expect $'\r\nauth\r\naccount\r\nopen_session\r\nREADY> ' 13
    printf '%s\n' 'shopt -q login_shell && /usr/bin/id && /usr/bin/tty && pwd && logout' >&4
fi
# Require EOF, not a timeout, extra output beyond the bound or a new prompt.
rc=0
IFS= read -r -t 15 -N 1024 tail <&3 || rc=$?
[[ $rc == 1 ]] || exit 14
exec 3<&- 4>&-
status=0
wait "$pid" || status=$?
if [[ $1 == stock ]]; then
    # The login parent no longer has a writable terminal on close. Require
    # both callbacks in order, not just the shell status or a printed prompt.
    mapfile -t events < /run/lifecycle
    [[ ${#events[@]} == 2 && ${events[0]} == open_session && ${events[1]} == close_session ]] || exit 15
fi
printf '%s%s' "$transcript" "$tail"
exit "$status"
'''


def dependencies(elf):
    # Never run login, PAM helpers or the client on the host, even via ldd.
    headers = subprocess.check_output(['readelf', '-Wd', elf], env=ENV, text=True, timeout=10)
    for name in re.findall(r'\(NEEDED\).*?\[([^]]+)\]', headers):
        if not re.fullmatch(r'[\w.+-]+', name):
            raise ValueError('unexpected library name')
        yield LIB / name


def stage(root):
    for directory in ('usr/bin', 'usr/lib/security', 'home/fixture', 'etc/pam.d', 'tmp', 'run', 'var/log'):
        (root / directory).mkdir(parents=True)
    for name, target in {'bin': 'usr/bin', 'lib': 'usr/lib', 'lib64': 'usr/lib', 'usr/bin/sh': 'bash'}.items():
        (root / name).symlink_to(target)
    subprocess.run(['cc', '-Wall', '-Wextra', '-Werror', '-O2', CLIENT, '-o', 'session',
                    '-lpam', '-lpam_misc'], cwd=root, env=dict(ENV, TMPDIR=str(root.parent)),
                   check=True, timeout=30)
    tools = ('bash', 'id', 'tty', 'uname', 'script', 'printenv', 'login', 'unix_chkpwd')
    files = [BIN / name for name in tools]
    files += [LIB / 'security' / f'pam_{name}.so' for name in ('unix', 'exec', 'deny')]
    files += [LIB / Path(LOADER).name, *dependencies(root / 'session')]
    sources = {}
    while files:
        path = files.pop()
        if path in sources:
            continue
        source = path.resolve(strict=True)
        st = source.stat()
        if (source.parent not in (BIN, LIB, LIB / 'security') or not source.is_file()
                or st.st_uid or not st.st_mode & 0o004 or st.st_mode & 0o022
                or (st.st_mode & 0o6000 and source != BIN / 'unix_chkpwd')):
            raise ValueError(f'not a public system ELF: {path}')
        sources[path] = source
        files.extend(dependencies(source))
    subprocess.run(['pacman', '-Qoq', *sources, *sources.values()], env=ENV,
                   stdout=subprocess.DEVNULL, check=True, timeout=15)
    for path, source in sources.items():
        dest = root / path.relative_to('/')
        shutil.copyfile(source, dest)
        # Copy bytes only. No set-ID bits, even for Arch's unix_chkpwd.
        dest.chmod(source.stat().st_mode & 0o777)
    (root / 'supervise').write_text(SUPERVISE)
    (root / 'etc/nsswitch.conf').write_text('passwd: files\ngroup: files\nshadow: files\n')
    (root / 'etc/login.defs').write_text('LOGIN_RETRIES 1\nLOGIN_TIMEOUT 12\n')
    (root / 'etc/profile').write_text("PS1='READY> '\n")


PROMPTS = b'login: Password: \r\n'
ACCOUNT = PROMPTS + b'auth\r\naccount\r\n'
SESSION = (ACCOUNT + b'open_session\r\nREADY> uid=1000(fixture) gid=1000(fixture) groups=1000(fixture)\r\n'
           b'/dev/pts/0\r\n/home/fixture\r\nclose_session\r\n')
EXPECTED = {
    'uid': b'login: refused identity (10)\r\n',
    'gid': b'login: refused identity (10)\r\n',
    'locked': PROMPTS + b'refused auth (7)\r\n',
    'expired': PROMPTS + b'auth\r\nYour account has expired; please contact your system administrator.\r\n'
                         b'refused account (13)\r\n',
    'denied': ACCOUNT + b'refused open (14)\r\n',
    'close': SESSION + b'refused close (14)\r\n',
    'session': SESSION,
    # Stock login runs in the separate guest already fixed at UID/GID 0.
    'stock': SESSION.removesuffix(b'close_session\r\n').replace(b'1000(fixture)', b'0(fixture)'),
}


def run_guest(root, case, password, digest):
    stock = case == 'stock'
    uid = gid = 0 if stock else 1000
    if case == 'uid':
        uid = 1001
    if case == 'gid':
        gid = 1001
    etc = root / 'etc'
    (etc / 'passwd').write_text(f'fixture:x:{uid}:{gid}:Guest:/home/fixture:/usr/bin/bash\n')
    (etc / 'group').write_text(f'fixture:x:{gid}:\n')
    expire = '1' if case == 'expired' else ''
    if case == 'locked':
        digest = '!' + digest
    (etc / 'shadow').write_text(f'fixture:{digest}:1:0:99999:7::{expire}:\n')
    (etc / 'shadow').chmod(0o600)
    stack = PAM
    if stock:
        # Separate PAM_TYPE-only observer in the private guest. Neither
        # credentials nor the host's PAM policy are passed to this helper.
        (root / 'observe-session').write_text('echo "$PAM_TYPE" >> /run/lifecycle\n')
        stack += 'session required pam_exec.so quiet /usr/bin/bash /observe-session\n'
    if case == 'denied':
        stack = stack.replace('session required', 'session requisite pam_deny.so\nsession required')
    if case == 'close':
        # A successful shell must not hide a failed pam_close_session.
        (root / 'only-open').write_text('[[ $PAM_TYPE == open_session ]]\n')
        stack += 'session required pam_exec.so quiet /usr/bin/bash /only-open\n'
    service = etc / 'pam.d' / ('login' if stock else 'form-session')
    service.write_text(stack)
    image = root.parent / 'root.cpio'
    archive(root, image, omit=root / ('session' if stock else 'usr/bin/login'))
    service.unlink()
    if stock:
        (root / 'observe-session').unlink()
    if case == 'close':
        (root / 'only-open').unlink()
    mode = ['--root', '--trace'] if stock else []
    result = subprocess.run([KERNEL, '--kvm', '--cpus', '1', *mode, '--stdin', '--report', '--memory', '512',
                             '--wall-ms', '30000', '--initramfs', image, '--', '/usr/bin/bash',
                             '--norc', '--noprofile', '/supervise', case], cwd=root.parent,
                            env=ENV, input=password, capture_output=True, timeout=40)
    image.unlink()
    output = result.stdout
    status = 0 if case in ('session', 'stock') else 1
    ending = f'\nForm Kernel: exit {status:#x} \n'.encode()
    if stock:
        # Require both the actual empty-list no-op and the entire transcript,
        # including PAM open and close around a verified login shell.
        cleared = rb'sys 0x74 0x0 0x0 0x[0-9a-f]+ =0x0 '
        # Bash may split its final printf at line boundaries. Inner writes
        # into the PTY have trace records too, but no console bytes.
        writes = re.findall(rb'sys 0x1 0x1 0x[0-9a-f]+ (0x[0-9a-f]+) (.*?)=(0x[0-9a-f]+) ',
                            output, re.DOTALL)
        match = (output.startswith(BANNER) and output.endswith(ending)
                 and output.count(b'sys 0x74 ') == 1 and re.search(cleared, output)
                 and all(n == rc == hex(len(data)).encode() for n, data, rc in writes if data)
                 and b''.join(data for _, data, _ in writes) == EXPECTED[case])
    else:
        match = output == BANNER + EXPECTED[case] + ending
    # Never include a potentially echoed secret in diagnostics.
    if result.returncode != status or result.stderr or not match or password.strip() in output:
        raise AssertionError(f'{case}: unexpected guest transcript or status {result.returncode}')


def main():
    if 0 in (os.getuid(), os.geteuid()):
        raise RuntimeError('run unprivileged')
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
        root = Path(tmp).resolve() / 'root'
        stage(root)
        password = secrets.token_hex(16).encode() + b'\n'
        digest = subprocess.check_output(['openssl', 'passwd', '-6', '-stdin'], input=password,
                                         env=ENV, timeout=10).decode().strip()
        if not re.fullmatch(r'\$6\$[./a-zA-Z0-9]{1,16}\$[./a-zA-Z0-9]{86}', digest):
            raise ValueError('unexpected fixture password format')
        for case in EXPECTED:
            run_guest(root, case, password, digest)
    print('KVM: UID/GID mismatch, lock, expiry, session denial and failed close rejected')
    print('KVM: fixed UID/GID 1000 PAM session, login shell, id, tty, logout and close passed')
    print('KVM: stock /usr/bin/login, fixed guest UID/GID 0, empty setgroups and PAM session passed')


if __name__ == '__main__':
    main()
