#!/usr/bin/python3 -I
"""Offline host Registry -> Form KVM smoke. Usage: test_solo_registry.py FORM-OS JCODE HARNESS

All three are absolute paths to trusted inputs. HARNESS is Jcode's prebuilt
src/bin/harness.rs (NoopProvider), never the JCODE guest payload. Linux x86-64,
Python 3.11+, bubblewrap with user namespaces, libseccomp and /dev/kvm required.
This exercises a portable publication, not checkout freshness or a model turn.
All mutable state is in one disposable directory below TMPDIR.
"""
import ctypes
import hashlib
import mmap
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time


ARTIFACTS = (
    'form-kernel', 'form-kernel.host.work', 'form-kernel.host.model',
    'form-kernel.elf', 'form-kernel.work', 'form-kernel.model',
    'form-fip', 'form-fip.work', 'form-fip.model',
)
PRIVATE = ('HOME', 'JCODE_HOME', 'TMPDIR', 'XDG_CONFIG_HOME', 'XDG_DATA_HOME',
           'XDG_CACHE_HOME', 'XDG_STATE_HOME', 'XDG_RUNTIME_DIR')


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def digest(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def observe():
    # Only reached inside the private PID/mount/network namespaces. No IP or
    # Unix socket creation even on loopback. Anonymous pipes remain available.
    sec = ctypes.CDLL('libseccomp.so.2')
    sec.seccomp_init.restype = ctypes.c_void_p
    ctx = ctypes.c_void_p(sec.seccomp_init(0x7fff0000))  # SCMP_ACT_ALLOW
    require(ctx, 'seccomp setup failed')
    for name in (b'socket', b'connect', b'bind', b'listen', b'accept', b'accept4'):
        nr = sec.seccomp_syscall_resolve_name(name)
        require(nr >= 0 and sec.seccomp_rule_add(ctx, 0x00050001, nr, 0) == 0,
                'could not deny socket operations')  # SCMP_ACT_ERRNO(EPERM)
    require(sec.seccomp_load(ctx) == 0, 'could not load socket filter')
    sec.seccomp_release(ctx)
    require(not os.access('.', os.W_OK) and not Path('/persist').exists(),
            'expected a read-only host workspace without /persist')
    seen = {}
    with subprocess.Popen(['/harness', '--cwd', os.getcwd()], stdin=subprocess.DEVNULL) as proc:
        while proc.poll() is None:
            for entry in Path('/proc').glob('[0-9]*'):
                try:
                    if not os.readlink(entry / 'exe').endswith('/form-kernel'):
                        continue
                    fds = seen.setdefault(entry.name, set())
                    for fd in (entry / 'fd').iterdir():
                        fds.add(os.readlink(fd))
                except OSError:  # A child exited or closed a descriptor.
                    continue
            time.sleep(0.01)
        require(proc.returncode == 0, f'harness exited {proc.returncode}')
    require(any('/dev/kvm' in fds and any('kvm-vm' in f for f in fds)
                and any('kvm-vcpu' in f for f in fds) for fds in seen.values()),
            'no Form kernel with KVM VM and vCPU observed')
    require(not Path('/persist').exists(), 'host unexpectedly gained /persist')


def check_result(work, text):
    # The official harness prints per-tool errors but still returns zero.
    for expected in ('Created sample.txt (2 lines)', '1\talpha\n    2\tbeta\n',
                     'Edited sample.txt: replaced 1 occurrence', 'applied 2 edits',
                     'sample.txt: modified', 'added.txt: created',
                     '[title] pwd\n/persist/project\n',
                     '--- [2] read ---\n    1\talpha2\n    2\tbeta1\n    3\tgamma\n'):
        require(expected in text, f'missing tool result: {expected!r}')
    for line in text.splitlines():
        if line.startswith(('[error]', 'Error:')):
            require(re.match(r'^(?:\[error\]|Error:) Unknown tool: (?:ls|invalid)\.', line), line)
    require(not list((work / 'host').iterdir()), 'host workspace changed')
    volume = work / 'volume' / 'form.volume'
    require(not volume.is_symlink() and volume.is_file() and volume.stat().st_size < 65536,
            'missing or unexpected private Form volume')
    data = volume.read_bytes()
    require(data.startswith(b'FRMDISK1') and b'/persist/project/sample.txtalpha2\nbeta1\ngamma\n' in data
            and b'/persist/project/added.txtadded\n' in data, 'wrong guest file contents')


def run(work, adapter, guest, harness):
    # Bind only the portable image and specified binaries, not a checkout,
    # host home, account, credential store, runtime socket or host working tree.
    args = ['/usr/bin/bwrap', '--unshare-all', '--die-with-parent', '--new-session',
            '--ro-bind', '/usr/bin', '/usr/bin', '--ro-bind', '/usr/lib', '/usr/lib',
            '--symlink', 'lib', '/usr/lib64', '--symlink', 'usr/bin', '/bin',
            '--symlink', 'usr/lib', '/lib', '--symlink', 'usr/lib', '/lib64',
            '--proc', '/proc', '--dev', '/dev', '--dev-bind', '/dev/kvm', '/dev/kvm',
            '--ro-bind', Path(__file__).resolve(), '/solo.py',
            '--ro-bind', harness, '/harness', '--ro-bind', guest, '/payload/jcode',
            '--ro-bind', adapter, '/image/form-os']
    for name in ARTIFACTS:
        src = adapter.parent / name
        require(src.is_file() and not src.is_symlink(), f'missing/indirect artifact: {name}')
        args.extend(['--ro-bind', src, '/image/' + name])
    env = dict(PATH='/usr/bin:/bin', LANG='C.UTF-8', SHELL='/bin/bash', USER='offline',
               LOGNAME='offline', JCODE_NO_TELEMETRY='1', JCODE_NO_UPDATE='1',
               JCODE_CHECK_UPDATES='false', JCODE_DISABLE_PRICING_REFRESH='1',
               JCODE_MEMORY_ENABLED='false', JCODE_AMBIENT_ENABLED='false',
               JCODE_SWARM_ENABLED='false', JCODE_MCP_TOOLS='false',
               JCODE_EXEC_WORKER='exec /image/form-os worker /payload/jcode /case/volume',
               JCODE_EXEC_WORKDIR='/persist/project')
    for key in PRIVATE:
        (work / key.lower()).mkdir(mode=0o700)
        env[key] = '/case/' + key.lower()
    (work / 'host').mkdir(mode=0o700)
    (work / 'volume').mkdir(mode=0o700)
    args.extend(['--bind', work, '/case', '--ro-bind', work / 'host', '/case/host',
                 '--symlink', env['TMPDIR'], '/tmp', '--chdir', '/case/host',
                 '--', '/usr/bin/python3', '-IBS', '/solo.py'])
    result = subprocess.run(args, cwd=work, env=env, stdin=subprocess.DEVNULL,
                            capture_output=True, text=True, encoding='utf-8', timeout=90)
    try:
        require(result.returncode == 0, f'isolated harness exited {result.returncode}')
        check_result(work, result.stdout)
    except RuntimeError:
        print(result.stderr[-2048:], result.stdout[-2048:], file=sys.stderr)
        raise
    return 'Unknown tool: ls.' in result.stdout


def main():
    require(len(sys.argv) == 4, 'usage: test_solo_registry.py FORM-OS JCODE HARNESS')
    adapter, guest, harness = map(Path, sys.argv[1:])
    for path in (adapter, guest, harness):
        require(path.is_absolute() and path.is_file(), f'expected absolute file: {path}')
    require(adapter.stat().st_size < 1048576 and adapter.read_bytes().startswith(b'#!/bin/bash'),
            'expected a published form-os adapter')
    require(not guest.samefile(harness), 'guest must never be used as host harness')
    # Catch wrong binaries. These markers do not authenticate untrusted inputs.
    with harness.open('rb') as f, mmap.mmap(f.fileno(), 0, access=mmap.ACCESS_READ) as m:
        for token in (b'Noop provider - tool harness does not invoke models.',
                      b'JCODE_EXEC_WORKER', b'JCODE_EXEC_WORKDIR', b'write sample.txt'):
            require(m.find(token) >= 0, 'expected the official offline jcode-harness')
    require(digest(guest).encode() in adapter.read_bytes(), 'guest does not match adapter pin')
    os.umask(0o077)
    base = os.environ.get('TMPDIR') or os.environ.get('JCODE_SCRATCH_DIR') or '/tmp'
    with tempfile.TemporaryDirectory(prefix='form-registry-', dir=base) as folder:
        legacy_ls = run(Path(folder).resolve(), adapter, guest, harness)
    print('PASS host Jcode NoopProvider Registry -> Form KVM (VM + vCPU): '
          'write/read/edit/multiedit/patch/apply_patch, pwd=/persist/project, '
          'batch read alpha2/beta1/gamma, both guest files persisted, host workspace empty')
    if legacy_ls:
        print('NOTE: legacy ls unavailable (including batch ls). Intentional invalid tool excluded.')


if __name__ == '__main__':
    try:
        if __file__ == '/solo.py' and len(sys.argv) == 1:
            observe()
        else:
            main()
    except (OSError, RuntimeError, ValueError, subprocess.TimeoutExpired) as exc:
        sys.exit(f'FAIL solo registry: {exc}')
