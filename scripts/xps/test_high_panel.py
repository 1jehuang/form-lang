"""Guest-only 2880x1800 padded framebuffer test on a synthetic 512 GiB BAR.

Run this module, not unittest discovery, for the real TCG pair. Not a test
of a physical panel, display engine, scanout timing or Intel GPU driver.
"""
import json
import os
from pathlib import Path
import subprocess
import tempfile
import time

if __package__:
    from . import compare, efi_guest, guest_build, padded_panel, panel_efi, scanout
    from .efi_kernel import digest, require, supervisor
else:
    import compare, efi_guest, guest_build, padded_panel, panel_efi, scanout
    from efi_kernel import digest, require, supervisor


def _read(path, limit):
    require(path.is_file() and not path.is_symlink(), 'missing display receipt')
    with path.open('rb') as f:
        data = f.read(limit + 1)
    require(len(data) <= limit, 'display receipt too large')
    return data


def _capture(d, keys, seconds):
    # The only extra device is a RAM-backed, synthetic PCI test device.
    # QMP and guest I/O never use a real terminal or any listening socket.
    cmd = efi_guest._qemu() + ['-device', 'pci-testdev,bus=pcie.0,addr=0x9,membar=32M,membar-backed=on',
                               '-qmp', 'stdio']
    frame = d / 'panel.raw'
    require(not frame.exists() and not frame.is_symlink(), 'stale panel')
    with tempfile.TemporaryFile(dir=d) as errors, subprocess.Popen(
            cmd, cwd=d, env={'LC_ALL': 'C', 'TMPDIR': str(d)}, stdin=subprocess.PIPE,
            stdout=subprocess.PIPE, stderr=errors, bufsize=0) as child:
        try:
            monitor = scanout._Monitor(child, time.monotonic() + seconds)
            cpu, = monitor.command('query-cpus-fast')
            bits = monitor.command('qom-get', path=cpu['qom-path'], property='phys-bits')
            require(type(bits) is int and bits == 40, 'expected the 40-bit TCG test processor')
            answer = scanout._trigger(monitor, d / 'wire', keys)
            require(answer == keys.answer, 'no terminal challenge')
            region = padded_panel.device(monitor.command('query-pci'))
            # Constant address, size and new filename. Never let guest data
            # select a host path or an address to dump.
            require(monitor.command('pmemsave', val=0x8000000000, size=32 << 20,
                                    filename='panel.raw') == {}, 'panel capture failed')
            screen = padded_panel.check(_read(frame, 32 << 20), answer)
            status = child.wait(timeout=monitor.remaining())
        finally:
            if child.poll() is None:
                child.kill()
                child.wait()
        errors.seek(0)
        require(not errors.read(1), 'unexpected emulator diagnostics')
    serial = _read(d / 'serial', 4 << 20)
    require(b'BdsDxe: starting Boot' in serial and b'/NVMe(' in serial and
            b'Exception' not in serial and b'failed to' not in serial, 'unexpected boot path')
    code, out, err, log = efi_guest.decode(_read(d / 'wire', 4 << 20), status)
    require(code == 124 and log == b'Form Kernel: x86_64\nForm Kernel: tick limit\n',
            'unexpected Form terminal exit')
    require(keys.receipt(compare.normalize(out + err)) == answer, 'wrong Form terminal reply')
    return {'bits': bits, 'device': region, 'form': screen}


def _pair(work, pkg, loader, application):
    flat = supervisor(pkg)
    files = {**compare.init_files(compare.arch_userspace.files()),
             '/etc/form-control.sh': compare.console_line.COMMAND}
    initrd, archive = compare.carrier('terminal', files, work)
    keys = compare.console_line.Prompt()
    # Reference uses VGA, not the synthetic BAR. Match the edited line in
    # both sessions. Only the Form test exercises the high padded layout.
    raw, linux = compare.linux_control.boot_display(compare.linux_control._KERNEL, initrd, work,
                                                   expanded=archive, keys=keys, expected_bar=0xc0000000)
    require(keys.receipt(compare.normalize(raw)) == linux['injected'] == keys.answer and
            linux['bar'] == 0xc0000000, 'wrong Linux terminal reply or aperture')
    with tempfile.TemporaryDirectory(dir=work) as tmp:
        d = Path(tmp)
        image = application(d, loader, flat, initrd, expanded=archive)
        efi_guest._bls(d, image, initrd, display=True)
        result = _capture(d, keys, min(600, 90 + (len(initrd) + len(archive)) // (128 << 10)))
    return dict(result, linux=linux, key=keys.answer, archive=digest(initrd),
                supervisor=digest((pkg / 'form-kernel.elf').read_bytes()), fixture=digest(loader[0]))


def main():
    os.nice(19)
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
        work = Path(tmp).resolve()
        pkg = guest_build.kernel_build(work)
        stage = work / 'panel'
        stage.mkdir()
        loader, application = panel_efi.build(stage, pkg.parents[1])
        print(json.dumps(_pair(stage, pkg, loader, application), sort_keys=True))


if __name__ == '__main__':
    main()
