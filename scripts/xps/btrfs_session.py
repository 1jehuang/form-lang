#!/usr/bin/env python3
"""Edit a private Btrfs project in a Form EFI guest. Only an explicit exit saves it."""
import argparse
from contextlib import contextmanager
import fcntl
import os
from pathlib import Path
import re
import secrets
import stat
from struct import unpack
import subprocess
import sys
import tempfile
import time

if __package__:
    from . import arch_userspace, boot_volume, compare, cow_linux, cow_media, efi_guest, guest_build
    from . import efi_kernel, scanout, test_persist_media as vm
else:
    import arch_userspace, boot_volume, compare, cow_linux, cow_media, efi_guest, guest_build
    import efi_kernel, scanout, test_persist_media as vm


_DISK = 'project.btrfs'
_LIMIT = 4 << 20
# Fixed, untrusted guest userspace. Bash reads actual tty1 lines, not a host-built
# script. The payload of write/append is literal text, never shell source.
_INIT = br'''#!/usr/bin/bash
set -eu
umask 022
export PATH=/usr/bin LC_ALL=C
exec 3<>/dev/tty1 2>&1
[[ -t 3 && -f /persist/marker && ! -L /persist/project ]]
changed=0
if [[ ! -d /persist/project ]]; then
    mkdir /persist/project
    changed=1
fi
cd /persist/project
help='ls [path], cat path, write path text, append path text, mkdir path, rm path
rmdir path, check path.form, check-rows path.form, sync, exit'
printf 'Form /persist/project\n%s\nOnly exit saves. Ctrl-C discards this session.\n' "$help"
while :; do
    printf '\036'
    IFS= read -r line <&3 || exit 1
    printf '%s\n' "$line"
    case "$line" in
        exit) sync /persist/marker; printf 'closed %s\n' "$changed"; exit 0 ;;
        sync) sync /persist/marker; printf 'Guest synced. Only exit publishes the project.\n'; continue ;;
        help) printf '%s\n' "$help"; continue ;;
        ls) ls -1; continue ;;
    esac
    op=${line%% *}
    args=${line#* }
    path=${args%% *}
    if [[ $args == "$line" || ! $path =~ ^[a-zA-Z0-9][a-zA-Z0-9._-]*(/[a-zA-Z0-9][a-zA-Z0-9._-]*)*$ ]]; then
        printf 'Use help or a relative project path.\n'
    elif [[ $args == "$path" ]]; then
        case "$op" in
            ls) ls -1 -- "$path" || : ;;
            cat) cat -- "$path" || : ;;
            check|check-rows)
                if [[ $path == *.form && -f $path && ! -L $path ]]; then
                    if [[ $op == check-rows ]]; then
                        form --check --kind rows "$path"
                    else
                        form --check "$path"
                    fi || printf 'Form check failed.\n'
                else
                    printf 'Choose a regular .form file.\n'
                fi ;;
            mkdir|rm|rmdir) if "$op" -- "$path"; then changed=1; fi ;;
            *) printf '%s\n' "$help" ;;
        esac
    elif [[ $op == write || $op == append ]]; then
        if [[ -d $path || -L $path || ( $path == */* && ! -d ${path%/*} ) ]]; then
            printf 'Choose a file in an existing directory.\n'
            continue
        fi
        if [[ $op == write ]]; then
            printf '%s\n' "${args#* }" > "$path"
        else
            printf '%s\n' "${args#* }" >> "$path"
        fi
        changed=1
    else
        printf '%s\n' "$help"
    fi
done
'''

# US AT layout in TtyRead.form. No host key events or raw monitor commands.
_PLAIN = "abcdefghijklmnopqrstuvwxyz1234567890-=[];'`\\,./"
_SHIFT = 'ABCDEFGHIJKLMNOPQRSTUVWXYZ!@#$%^&*()_+{}:"~|<>?'
_CODES = list(_PLAIN[:36]) + ('minus equal bracket_left bracket_right semicolon apostrophe '
                             'grave_accent backslash comma dot slash').split()
_KEYS = {c: (key, shift) for shift, chars in enumerate((_PLAIN, _SHIFT))
         for c, key in zip(chars, _CODES, strict=True)}
_KEYS.update({' ': ('spc', False), '\n': ('ret', False)})


def _send(monitor, line):
    for c in line + '\n':
        key, shifted = _KEYS[c]
        chord = ('shift', key) if shifted else (key,)
        events = [dict(type='key', data=dict(down=down, key=dict(type='qcode', data=k)))
                  for down in (True, False) for k in (chord if down else reversed(chord))]
        if monitor.command('input-send-event', events=events) != {}:
            raise ValueError('unexpected keyboard response')
        time.sleep(0.01)  # Do not fill the small virtual PS/2 FIFO. Verify the echo too.


def _reply(wire, monitor):
    """Consume complete framed writes up to a standalone guest prompt."""
    def take(n):
        data = bytearray()
        if wire.tell() + n > _LIMIT:
            raise ValueError('session output limit exceeded')
        while len(data) < n:
            part = wire.read(n - len(data))
            if part:
                data.extend(part)
            elif monitor.process.poll() is not None:
                raise ValueError('guest stopped without a prompt')
            else:
                time.sleep(min(monitor.remaining(), 0.02))
        return bytes(data)

    banner = vm._BANNER if wire.tell() == 0 else b''
    out, log = bytearray(), bytearray()
    while True:
        tag, size = unpack('<BH', take(3))
        if tag not in (1, 3) or not 0 < size <= 16384:
            raise ValueError('invalid session frame')
        data = take(size)
        if tag == 1 and data == b'\036':
            if log != banner or re.search(rb'[^ -~\n]', out):
                raise ValueError('invalid session output')
            return bytes(out)
        (out if tag == 1 else log).extend(data)


def _talk(child, wire):
    monitor = scanout._Monitor(child, time.monotonic() + 270)
    transcript = bytearray()
    echo = b''
    while True:
        out = _reply(wire, monitor)
        if not out.startswith(echo):
            raise ValueError('guest did not receive the exact command')
        transcript.extend(out + b'\036')
        print(out[len(echo):].decode('ascii'), end='', flush=True)
        line = input('form> ')
        while not re.fullmatch(r'[ -~]{1,255}', line):
            line = input('Enter 1..255 printable ASCII characters: ')
        monitor.end = time.monotonic() + 90
        _send(monitor, line)
        echo = line.encode('ascii') + b'\n'
        if line == 'exit':
            code = child.wait(timeout=monitor.remaining())
            wire.seek(0)
            raw = wire.read(_LIMIT + 1)
            if len(raw) > _LIMIT:
                raise ValueError('session output limit exceeded')
            result = efi_guest.decode(raw, code)
            changed = result[1].endswith(b'closed 1\n')
            ending = b'exit\nclosed 1\n' if changed else b'exit\nclosed 0\n'
            vm._check(result, 0, bytes(transcript) + ending)
            return changed


def _images(work, pkg):
    root = pkg.parents[1]
    loader, flat = compare._images(work, pkg)
    compiler = (root / 'form').read_bytes()
    if efi_kernel.digest(compiler) != efi_kernel._inputs(root)[1]:
        raise ValueError('compiler changed during packaging')
    return loader, flat, compiler


def _build(work):
    print('Building and checking the Form guest. This may take tens of minutes.', flush=True)
    return _images(work, guest_build.kernel_build(work))


def _boot(d, created):
    loader, flat, compiler = _build(d)
    tools = ('bash', 'cat', 'ls', 'mkdir', 'rm', 'rmdir', 'sync')
    files = arch_userspace._files(tuple('/usr/bin/' + name for name in tools))
    files['/usr/bin/form'] = compiler
    initrd, plain = compare.carrier('persistent', {**files, '/init': _INIT}, d)
    image = efi_guest.application(d, loader, flat, initrd, expanded=plain)
    efi_guest._bls(d, image, initrd, display=True)
    cmd = vm._command(designated=True) + ['-device', 'VGA,vgamem_mb=16', '-qmp', 'stdio']
    # The checked build can be long. Revalidate the original inode at launch.
    if not os.path.samestat(_private(d / 'persist.raw'), created):
        raise ValueError('stage replaced before boot')
    with (d / 'wire').open('x+b', buffering=0) as wire, tempfile.TemporaryFile(dir=d) as err, \
            subprocess.Popen(cmd, cwd=d, env={'LC_ALL': 'C', 'TMPDIR': str(d)}, bufsize=0,
                             stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=err) as child:
        try:
            changed = _talk(child, wire)
        finally:
            if child.poll() is None:
                child.kill()
                child.wait()
        err.seek(0)
        if err.read(1):
            raise ValueError('unexpected emulator diagnostics')
    vm._serial(d)
    return changed


def _check(d, fd):
    # Only an inherited descriptor for our disposable copy, never the user's path.
    result = subprocess.run(['/usr/bin/btrfs', 'check', '--readonly', '--check-data-csum',
                             f'/proc/self/fd/{fd}'], pass_fds=(fd,), cwd=d,
                            env={'LC_ALL': 'C', 'TMPDIR': str(d)}, stdin=subprocess.DEVNULL,
                            capture_output=True, timeout=90)
    if result.returncode or result.stdout.count(b'no error found') != 1:
        raise ValueError('btrfs check failed')


@contextmanager
def _project(path, new):
    uid = os.getuid()
    if not uid or uid != os.geteuid():
        raise ValueError('run as an ordinary user')
    path = path.absolute()
    boot_volume._directory(path.parent)
    if path == Path.home():
        raise ValueError('use a dedicated project directory')
    for parent in path.parents:
        st = parent.lstat()
        if st.st_uid not in (uid, 0) or (st.st_mode & 0o022 and not st.st_mode & stat.S_ISVTX):
            raise ValueError('expected trusted project ancestors')
    if new:
        path.mkdir(mode=0o700, exist_ok=True)
    fd = os.open(boot_volume._directory(path), os.O_DIRECTORY | os.O_NOFOLLOW)
    try:
        st = os.fstat(fd)
        if st.st_uid != uid or stat.S_IMODE(st.st_mode) != 0o700:
            raise ValueError('expected an owned, private 0700 project directory')
        fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
        names = os.listdir(fd)
        if new and names:
            raise ValueError('new project directory is not empty')
        if not new and any(n != _DISK and not n.startswith('.session-') for n in names):
            raise ValueError('unrelated files in project directory')
        yield path, fd
    finally:
        os.close(fd)


def _private(path):
    st = path.lstat()
    if (not stat.S_ISREG(st.st_mode) or st.st_nlink != 1 or st.st_uid != os.getuid() or
            stat.S_IMODE(st.st_mode) != 0o600 or st.st_size != cow_media.SIZE):
        raise ValueError('expected an owned, private, single-link 128 MiB regular file')
    return st


def _candidate(stage, before, start, check):
    with stage.open('x+b') as disk:
        os.fchmod(disk.fileno(), 0o600)
        disk.write(before)
        disk.flush()
        created = os.fstat(disk.fileno())
        cow_linux._same_disk(stage, created)
        if check:
            with boot_volume._regular(stage, 'rb') as pinned:
                if not os.path.samestat(created, os.fstat(pinned.fileno())):
                    raise ValueError('check target replaced')
                _check(stage.parent, pinned.fileno())
            changed = False
        else:
            changed = _boot(stage.parent, created)
        cow_linux._same_disk(stage, created)
        disk.seek(0)
        after = disk.read(cow_media.SIZE + 1)
        state = cow_media.inspect(after)
        # Even a read-only guest can sync. Discard its scratch generation.
        if (state.fsid != start.fsid or check and after != before or
                (changed or after != before) and state.generation <= start.generation):
            raise ValueError('unexpected filesystem transition')
        if changed:
            os.fsync(disk.fileno())
        return state if changed else None, created


def _session(directory, *, new=False, check=False):
    if new and check:
        raise ValueError('check requires an existing project')
    with _project(directory, new) as (path, fd):
        target = path / _DISK
        if new:
            before = cow_linux.initial(path, secrets.token_hex(16).encode('ascii') + b'\n')
        else:
            prior = _private(target)
            with boot_volume._regular(target, 'rb') as f:
                if not os.path.samestat(prior, os.fstat(f.fileno())):
                    raise ValueError('project replaced while opening')
                before = f.read(cow_media.SIZE + 1)
        start = cow_media.inspect(before)
        with tempfile.TemporaryDirectory(dir=path, prefix='.session-') as tmp:
            stage = Path(tmp) / 'persist.raw'
            state, created = _candidate(stage, before, start, check)
            if (not os.path.samestat(path.lstat(), os.fstat(fd)) or
                    not os.path.samestat(_private(stage), created)):
                raise ValueError('project directory or stage replaced')
            if new:
                if target.exists() or target.is_symlink() or state is None:
                    raise ValueError('expected a fresh project')
            else:
                now = _private(target)
                if not os.path.samestat(prior, now) or now.st_ctime_ns != prior.st_ctime_ns:
                    raise ValueError('project changed during session')
            if state is None:
                label = 'btrfs check --readonly --check-data-csum passed' if check else 'Unchanged'
                print(label + ', generation', start.generation)
                return
            os.replace(stage, _DISK, dst_dir_fd=fd)
            os.fsync(fd)
            if new:
                parent = os.open(path.parent, os.O_DIRECTORY | os.O_NOFOLLOW)
                try:
                    os.fsync(parent)
                finally:
                    os.close(parent)
            print('Saved Btrfs generation', state.generation)


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--new', action='store_true', help='start in a new or empty 0700 directory')
    mode.add_argument('--check', action='store_true', help='check a copy with Linux btrfs-progs, no boot')
    parser.add_argument('directory', type=Path, help='dedicated private project directory, never a device or image')
    args = parser.parse_args()
    try:
        _session(args.directory, new=args.new, check=args.check)
    except (EOFError, KeyboardInterrupt):
        sys.exit('\nSession interrupted. Use exit for a checked save.')
    except (OSError, RuntimeError, ValueError, subprocess.SubprocessError) as exc:
        sys.exit(f'Btrfs session failed: {exc}')


if __name__ == '__main__':
    main()
