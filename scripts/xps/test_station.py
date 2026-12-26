"""Joint, guest-only workstation exercise. Never pass media paths or host inputs.

Run as a script for two resident TCG boots and one Linux filesystem check.
Sixteen virtual CPUs are present, not evidence of multiprocessor execution
by Form. This memory-backed test device is not a GPU or a physical display.
"""
import argparse
import json
import os
from pathlib import Path
import re
import secrets
import subprocess
import tempfile
import time

if __package__:
    from . import (arch_userspace, compare, console_edit, console_nano, cow_linux, cow_media,
                   editor_row, guest_build, linux_control, live_console, padded_panel, panel_efi,
                   root_media, scanout, station_board, station_session, test_high_panel,
                   test_persist_media as volumes)
    from .efi_kernel import digest, require, supervisor
else:
    import arch_userspace, compare, console_edit, console_nano, cow_linux, cow_media
    import editor_row, guest_build
    import linux_control, live_console, padded_panel, panel_efi, root_media, scanout, station_board
    import station_session, test_high_panel, test_persist_media as volumes
    from efi_kernel import digest, require, supervisor


def _armed(frames):
    # Only a complete line on one *decoded* output channel can release keys.
    out, err, log = map(bytes, frames.channels)
    lines = [row for buf in (out, err) for row in buf.replace(b'\r\n', b'\n').split(b'\n')[:-1]
             if b'FORM TTY' in row]
    if not lines:
        return False
    require(log == live_console._BANNER and lines == [b'FORM TTY ARMED'] and
            (out + err).count(b'FORM TTY') == 1 and b'FORM CONTROL' not in out + err,
            'out-of-order keyboard challenge')
    return True


def _nano(monitor, directory, keys, pictures):
    require(type(keys) is console_nano.Prompt and type(pictures) is dict and not pictures,
            'invalid editor capture request')
    a, b, _, d = keys.answer
    station_board.device(monitor.command('query-pci'))

    def sample(n):
        # Capture dirty text after the typo but before deletion, then after
        # the shifted replacement but *before* either half of Ctrl-X.
        if n == 5:
            label, expected = 'typo', a + 'x' + b + d
        elif n == 11:
            label, expected = 'corrected', keys.answer
        else:
            return
        require(list(pictures) == ([] if n == 5 else ['typo']), 'unexpected editor checkpoint')
        frame = directory / (label + '.raw')
        require(not frame.exists() and not frame.is_symlink(), 'stale editor capture')
        # First text row below the title in the 80 by 25 VT in the guest-only test aperture.
        # The QMP endpoint cannot supply the filename, address or size.
        time.sleep(min(monitor.remaining(), 0.45))
        address = 0x8000000000 + (48 + 16) * 12288
        size = 16 * 12288
        require(monitor.command('pmemsave', val=address, size=size, filename=frame.name) == {},
                'editor capture failed')
        pictures[label] = editor_row.check(test_high_panel._read(frame, size), expected)

    sent = scanout._edit(monitor, keys, after_pair=sample)
    require(list(pictures) == ['typo', 'corrected'], 'missing editor capture')
    return sent


def _interact(monitor, wire, keys, *, pictures=None):
    frames = live_console._Frames()
    sent = None
    while not frames.done:
        require(monitor.process.poll() is None, 'guest exited before live receipt')
        if wire.exists():
            require(wire.is_file() and not wire.is_symlink(), 'unexpected frame transport')
            with wire.open('rb') as stream:
                stream.seek(frames.total)
                chunk = stream.read(65536)
            if chunk:
                frames.feed(chunk)
                require(not any(b'Failed to start Guest PID 1 sentinel' in channel
                                for channel in frames.channels), 'service startup failed')
                if sent is None and _armed(frames):
                    if type(keys) is console_nano.Prompt:
                        sent = _nano(monitor, wire.parent, keys, pictures)
                    else:
                        sent = scanout._edit(monitor, keys)
                continue
        time.sleep(min(monitor.remaining(), 0.02))
    require(sent == keys.answer and not frames.pending, 'missing edit or truncated response')
    return frames


def _measure(d, monitor, keys):
    paths = station_board.threads(monitor.command('query-cpus-fast'))
    for path in paths:
        bits = monitor.command('qom-get', path=path, property='phys-bits')
        require(type(bits) is int and bits == 40, 'unexpected physical address width')
    frame = d / 'panel.raw'
    require(not frame.exists() and not frame.is_symlink(), 'stale framebuffer capture')
    region = station_board.device(monitor.command('query-pci'))
    # Capture just the provider's 32 MiB window in the 256 MiB test BAR.
    # No guest (or QMP response) supplies a path, address or size.
    require(monitor.command('pmemsave', val=0x8000000000, size=32 << 20,
                            filename='panel.raw') == {}, 'panel capture failed')
    screen = padded_panel.check(test_high_panel._read(frame, 32 << 20), keys.answer)
    return dict(cpus_present=len(paths), phys_bits=40, device=region, panel=screen)


def _observe(d, keys):
    cmd = station_board.command(volumes._command(designated=True))
    wire = d / 'wire'
    require(not wire.exists() and not wire.is_symlink(), 'stale console data')
    with tempfile.TemporaryFile(dir=d) as err, subprocess.Popen(
            cmd, cwd=d, env={'LC_ALL': 'C', 'TMPDIR': str(d)}, stdin=subprocess.PIPE,
            stdout=subprocess.PIPE, stderr=err, bufsize=0) as child:
        try:
            monitor = scanout._Monitor(child, time.monotonic() + 600)
            pictures = {}
            frames = _interact(monitor, wire, keys, pictures=pictures)
            measured = _measure(d, monitor, keys)
            if type(keys) is console_nano.Prompt:
                measured['editor'] = pictures
            require(wire.stat().st_size == frames.total and child.poll() is None,
                    'unexpected output or exit during measurement')
        finally:
            if child.poll() is None:
                child.terminate()
            try:
                status = child.wait(timeout=5)
            except subprocess.TimeoutExpired:
                child.kill()
                child.wait()
                raise
        err.seek(0)
        expected = rb'qemu-system-x86_64: terminating on signal 15 from pid %d \([^)\n]+\)\n' % os.getpid()
        require(status == 0 and re.fullmatch(expected, err.read(1024)), 'unexpected QEMU termination')
    volumes._serial(d, 'bridge')
    out, diag, log = map(bytes, frames.channels)
    require(log == live_console._BANNER and wire.stat().st_size == frames.total,
            'invalid live supervisor trace')
    return out + diag, measured


def _session(work, loader, application, flat, files, previous, token=None, *, nano=False):
    writing = token is None
    marker = secrets.token_hex(16)
    records = compare.system_tree(files, marker)
    name = '/etc/form-control.sh'
    # Keep the service active after DONE while inspecting guest memory.
    records[name] = station_session.script(records[name], writing, nano=nano) + b'/usr/bin/sleep 60\n'
    require(not any(p == '/persist' or p.startswith('/persist/') for p in records),
            'reserved mount point')
    cow_media.inspect(previous)
    with tempfile.TemporaryDirectory(dir=work) as tmp:
        d = Path(tmp)
        tree = root_media.prepare_system(d, records).by_uuid()
        image = application(d, loader, flat, tree.archive)
        tree.populate(d, image)
        data = d / 'persist.raw'
        with data.open('xb') as f:
            f.write(previous)
            created = os.fstat(f.fileno())
        # Do not generate the keyboard answer until the boot disk is final.
        keys = console_nano.Prompt() if nano and writing else console_edit.Prompt()
        if not writing:
            # The second challenge must exercise a different edit.
            for _ in range(8):
                if keys.answer.encode('ascii') != token[33:37]:
                    break
                keys = console_edit.Prompt()
        if writing:
            token = f'{marker} {keys.answer}\n'.encode('ascii')
            require(token not in previous and token not in tree.archive, 'prefilled answer')
        else:
            require(token[:32] not in tree.archive and keys.answer.encode() != token[33:37],
                    'repeated challenge or preloaded answer')
        output, result = _observe(d, keys)
        result.update(compare.live_service(output, marker, fsid=tree.selector))
        station_session.check(output, keys, token, writing)
        cow_linux._same_disk(data, created)
        changed = data.read_bytes()
        if not writing:
            require(changed == previous, 'cold read changed storage')
        return result, changed, token


def exercise(work, pkg, loader, application, *, nano=False):
    require(type(nano) is bool, 'unexpected station editor')
    flat = supervisor(pkg)
    tools = arch_userspace.nano_tools() if nano else arch_userspace.editor_tools()
    files = compare.init_files({**arch_userspace.files(), **tools})
    marker = secrets.token_hex(16).encode('ascii') + b'\n'
    original = cow_linux.initial(work, marker)
    warm, saved, token = _session(work, loader, application, flat, files, original, nano=nano)
    state = cow_media.transition(original, saved)
    expected = {'marker': marker, 'input': token}
    if nano:
        expected.update(input=token[:32] + b'\n', note=token[33:])
    cow_linux.verify(work, saved, expected)
    cold, _, _ = _session(work, loader, application, flat, files, saved, token, nano=nano)
    return dict(warm=warm, cold=cold, generation=state.generation, volume=digest(saved),
                supervisor=digest((pkg / 'form-kernel.elf').read_bytes()), fixture=digest(loader[0]))


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument('--nano', action='store_true', help='compare guest nano and persist its edit')
    args = parser.parse_args()
    os.nice(19)
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
        work = Path(tmp).resolve()
        pkg = guest_build.kernel_build(work)
        stage = work / 'station'
        stage.mkdir()
        ordinary, (loader, app) = panel_efi.pair(stage, pkg.parents[1])
        if args.nano:
            reference, failures = compare.check_terminal(
                stage, linux_control._KERNEL, ordinary, supervisor(pkg),
                compare.init_files(arch_userspace.files()), nano=True)
            require(not failures, '; '.join(failures))
        result = exercise(stage, pkg, loader, app, nano=args.nano)
        if args.nano:
            result['paired_editor'] = reference
        print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()
