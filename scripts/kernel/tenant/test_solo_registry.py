#!/usr/bin/python3 -I
"""Offline host Registry -> Form KVM smoke. Usage: test_solo_registry.py FORM-OS JCODE HARNESS

All three are absolute paths to trusted inputs. HARNESS is Jcode's prebuilt
src/bin/harness.rs (NoopProvider), never the JCODE guest payload. Linux x86-64,
Python 3.11+, bubblewrap with user namespaces, libseccomp and /dev/kvm required.
This exercises a portable publication, not checkout freshness or a model turn.
Only the disposable volume survives from the Registry run to the cold readback.
"""
import ctypes
import hashlib
import json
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
WORKER = ('/image/form-os', 'worker', '/payload/jcode', '/volume')
PROJECT = '/persist/project'
FILES = {'sample.txt': b'alpha2\nbeta1\ngamma\n', 'added.txt': b'added\n'}


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def digest(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def wait_for_vm(proc):
    # Only inspect processes in this invocation's private PID namespace.
    while proc.poll() is None:
        for entry in Path('/proc').glob('[0-9]*'):
            try:
                if not os.readlink(entry / 'exe').endswith('/form-kernel'):
                    continue
                fds = {os.readlink(fd) for fd in (entry / 'fd').iterdir()}
            except OSError:  # A child exited or closed a descriptor.
                continue
            if ('/dev/kvm' in fds and any('kvm-vm' in f for f in fds)
                    and any('kvm-vcpu' in f for f in fds)):
                return
        time.sleep(0.01)
    raise RuntimeError(f'no Form kernel with KVM VM and vCPU observed before exit {proc.returncode}')


def readback(proc):
    # The harness starts with a write. Never rerun it to test persistence.
    # One read-only exec-worker hook consumes stdin and hashes both files in
    # the guest. Keep the pipe open until the reply so EOF cannot cancel it.
    request = dict(type='run_hook', id=1, working_dir=PROJECT, timeout_ms=8000,
                   stdin_json='{}\n', command='IFS= read -r line && /usr/bin/sha256sum sample.txt added.txt')
    proc.stdin.write(json.dumps(request).encode() + b'\n')
    proc.stdin.flush()
    reply = proc.stdout.readline(4096)
    proc.stdin.close()
    require(reply.endswith(b'\n') and not proc.stdout.read(1), 'expected one complete readback reply')
    sys.stdout.buffer.write(reply)


def observe(reopen):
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
    cmd = WORKER if reopen else ['/harness', '--cwd', os.getcwd()]
    with subprocess.Popen(cmd, stdin=subprocess.PIPE if reopen else subprocess.DEVNULL,
                          stdout=subprocess.PIPE if reopen else None) as proc:
        wait_for_vm(proc)
        if reopen:
            readback(proc)
        require(proc.wait() == 0, f'{cmd[0]} exited {proc.returncode}')
    require(not Path('/persist').exists(), 'host unexpectedly gained /persist')


def check_result(volume, text):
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
    image = volume / 'form.volume'
    require(not image.is_symlink() and image.is_file() and image.stat().st_size < 65536,
            'missing or unexpected private Form volume')
    # These markers alone also match a corrupt image or a longer file.
    data = image.read_bytes()
    markers = (f'{PROJECT}/{name}'.encode() + contents for name, contents in FILES.items())
    require(data.startswith(b'FRMDISK1') and all(m in data for m in markers), 'missing volume markers')


def check_readback(text):
    hashes = ''.join(f'{hashlib.sha256(data).hexdigest()}  {name}\n' for name, data in FILES.items())
    outcome = dict(exit_code=0, stdout=hashes, stderr='', timed_out=False)
    expected = dict(type='hook_result', id=1, outcome=outcome)
    # Compare JSON types too: Python considers true == 1 and false == 0.
    require(json.dumps(json.loads(text), sort_keys=True) == json.dumps(expected, sort_keys=True),
            'reopened guest did not recover both exact files')


def run(work, volume, adapter, guest, harness=None):
    # Bind only the portable image and specified binaries, not a checkout,
    # host home, account, credential store, runtime socket or host working tree.
    args = ['/usr/bin/bwrap', '--unshare-all', '--die-with-parent', '--new-session',
            '--ro-bind', '/usr/bin', '/usr/bin', '--ro-bind', '/usr/lib', '/usr/lib',
            '--symlink', 'lib', '/usr/lib64', '--symlink', 'usr/bin', '/bin',
            '--symlink', 'usr/lib', '/lib', '--symlink', 'usr/lib', '/lib64',
            '--proc', '/proc', '--dev', '/dev', '--dev-bind', '/dev/kvm', '/dev/kvm',
            '--ro-bind', Path(__file__).resolve(), '/solo.py',
            '--bind', volume, '/volume', '--ro-bind', guest, '/payload/jcode',
            '--ro-bind', adapter, '/image/form-os']
    for name in ARTIFACTS:
        src = adapter.parent / name
        require(src.is_file() and not src.is_symlink(), f'missing/indirect artifact: {name}')
        args.extend(['--ro-bind', src, '/image/' + name])
    env = dict(PATH='/usr/bin:/bin', LANG='C.UTF-8', SHELL='/bin/bash', USER='offline',
               LOGNAME='offline', JCODE_NO_TELEMETRY='1', JCODE_NO_UPDATE='1',
               JCODE_CHECK_UPDATES='false', JCODE_DISABLE_PRICING_REFRESH='1',
               JCODE_MEMORY_ENABLED='false', JCODE_AMBIENT_ENABLED='false',
               JCODE_SWARM_ENABLED='false', JCODE_MCP_TOOLS='false')
    if harness is not None:
        args.extend(['--ro-bind', harness, '/harness'])
        env.update(JCODE_EXEC_WORKER='exec ' + ' '.join(WORKER), JCODE_EXEC_WORKDIR=PROJECT)
    for key in PRIVATE:
        (work / key.lower()).mkdir(mode=0o700)
        env[key] = '/case/' + key.lower()
    (work / 'host').mkdir(mode=0o700)
    stage = 'registry' if harness is not None else 'reopen'
    args.extend(['--bind', work, '/case', '--ro-bind', work / 'host', '/case/host',
                 '--symlink', env['TMPDIR'], '/tmp', '--chdir', '/case/host',
                 '--', '/usr/bin/python3', '-IBS', '/solo.py', stage])
    result = subprocess.run(args, cwd=work, env=env, stdin=subprocess.DEVNULL,
                            capture_output=True, text=True, encoding='utf-8', timeout=90)
    try:
        require(result.returncode == 0, f'isolated {stage} exited {result.returncode}')
        require(not list((work / 'host').iterdir()), 'host workspace changed')
        if harness is not None:
            check_result(volume, result.stdout)
        else:
            require(not result.stderr, 'unexpected readback diagnostics')
            check_readback(result.stdout)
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
        top = Path(folder).resolve()
        volume = top / 'volume'
        volume.mkdir(mode=0o700)
        with tempfile.TemporaryDirectory(dir=top) as first:
            legacy_ls = run(Path(first), volume, adapter, guest, harness)
        # Reclaim all first-run state, including any leftover boot snapshot,
        # before starting a new namespace without the host harness.
        with tempfile.TemporaryDirectory(dir=top) as second:
            run(Path(second), volume, adapter, guest)
    print('PASS host Jcode NoopProvider Registry -> Form KVM (VM + vCPU): '
          'write/read/edit/multiedit/patch/apply_patch, pwd=/persist/project, '
          'batch read alpha2/beta1/gamma, both files verified after cold KVM reopen, host workspaces empty')
    if legacy_ls:
        print('NOTE: legacy ls unavailable (including batch ls). Intentional invalid tool excluded.')


if __name__ == '__main__':
    try:
        if __file__ == '/solo.py' and sys.argv[1:] in (['registry'], ['reopen']):
            observe(sys.argv[1] == 'reopen')
        else:
            main()
    except (OSError, RuntimeError, ValueError, subprocess.TimeoutExpired) as exc:
        sys.exit(f'FAIL solo registry: {exc}')
