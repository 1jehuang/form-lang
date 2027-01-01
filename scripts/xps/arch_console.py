#!/usr/bin/env python3
"""Boot a self-contained Form + Arch RAM console on a private, read-only guest medium.

No disk arguments, host share, boot entry, external network or EFI variables.
By default check the complete handoff. --run presents this same VM in a window.
"""
import argparse
from contextlib import contextmanager
from hashlib import sha256
import json
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile
import time

if __package__:
    from . import ap_threads, arch_userspace, console_io, efi_kernel as efi, firmware_boot, guest_build
    from . import fb_foot, linux_control, local_web, native_boot, niri_fb, text_screen
else:
    import ap_threads, arch_userspace, console_io, efi_kernel as efi, firmware_boot, guest_build
    import fb_foot, linux_control, local_web, native_boot, niri_fb, text_screen


WARNING = b'Form Arch RAM. No save. R then Enter to leave EFI. Esc cancels.'
# One line each on the 80-column console, with room before auto-wrap.
BANNER = 'Form Kernel / Arch Linux: RAM only, no external network or disk. Niri F12: text'
HELP = 'niri-desk, desk, nano, git, preview, form --check --kind rows /demo.form, exit'
PROMPT = 'form> '
INIT = br'''#!/usr/bin/bash
export PATH=/usr/bin:/bin LC_ALL=C TERM=linux INPUTRC=/dev/null HOME=/tmp
export HISTFILE=/dev/null EDITOR=nano SHELL=/usr/bin/bash
exec 0<>/dev/tty1 1<>/dev/tty0 2>&1 || exit 1
[[ -t 0 && -t 1 ]] || exit 1
cd /tmp || exit 1
printf '\033[2J\033[H%s\n%s\n' 'BEGIN_BANNER' 'BEGIN_HELP'
/usr/bin/script -qe /dev/null -- /usr/bin/bash --noprofile --rcfile /etc/console.rc -i
printf '\033[2J\033[HSession ended. RAM files discarded on reset.\n'
exit 0
'''.replace(b'BEGIN_BANNER', BANNER.encode()).replace(b'BEGIN_HELP', HELP.encode())
DEMO = b'''registers x result
result = x + x

theorem doubled : out1 = in0 + in0 by affine
'''
# Read by Git in both shells. No host identity, hooks or remote helpers.
GIT = b'''[init]
    defaultBranch = main
    templateDir = /etc/git-template
[user]
    name = Form Offline
    email = offline@localhost
    useConfigOnly = true
[protocol]
    allow = never
[core]
    pager = cat
'''


def system(root, work):
    """Only public package-owned dependencies, fixed userland and the checked Form binary."""
    tools = ('bash script ls cat uname sleep mkdir id head tail wc date grep sed sort rm cp mv '
             'git diff touch find clear less sha256sum')
    files = arch_userspace._files(tuple('/usr/bin/' + name for name in tools.split()))
    for additions in (arch_userspace.nano_tools(), fb_foot.files(work), niri_fb.files(work),
                      ap_threads.files(work), local_web.files()):
        efi.require(all(files[name] == additions[name] for name in files.keys() & additions.keys()),
                    'different versions of a shared userland dependency')
        files.update(additions)
    compiler = (root / 'form').read_bytes()
    efi.require(efi.digest(compiler) == efi._inputs(root)[1], 'Form changed while packaging')
    files.update({'/usr/bin/form': compiler, '/bin/sh': linux_control.Link('/usr/bin/bash'),
                  '/sbin/init': INIT, '/demo.form': DEMO,
                  '/etc/gitconfig': GIT, '/etc/git-template': None,
                  '/etc/console.rc': ("PS1='" + PROMPT + "'\n").encode()})
    return linux_control.embedded(files)


def bundle(console, archive, work):
    """Disjoint from the fixed-length guest transport. Bind both objects as staged."""
    efi.require(type(console) is bytes and len(console) == efi.LOW_BYTES, 'bad supervisor size')
    efi.require(type(archive) is bytes and 110 <= len(archive) <= linux_control.EMBEDDED_LIMIT and
                archive.startswith(b'070701'), 'expected one plain system tree')
    # The PE can coexist with a full firmware file buffer. Compress the
    # immutable archive before allocating the supervisor's 1 GiB arena.
    # zFrame's existing 64 MiB bound stays in force for each input/output.
    frames = [struct.pack('<8sQ', b'FRMZCP01', len(archive)), sha256(archive).digest()]
    for offset in range(0, len(archive), 32 << 20):
        plain = archive[offset:offset + (32 << 20)]
        frame = guest_build.run(work, 'zstd', '--single-thread', '--check', '-q', '-c', data=plain)
        efi.require(frame.startswith(b'\x28\xb5\x2f\xfd') and 9 <= len(frame) <= 64 << 20,
                    'bad embedded Zstd frame')
        frames.extend((struct.pack('<I', len(frame)), frame))
    wire = b''.join(frames)
    efi.require(110 <= len(wire) <= linux_control.EMBEDDED_LIMIT, 'bad packed length')
    prefix = struct.pack('<QQ', len(wire), 16 + len(console) + 72 + len(wire))
    return (prefix + console + sha256(wire).digest() + bytes(8) +
            sha256(console).digest() + wire)


def application(pkg, work):
    """Consume one *complete* checked build. Never accept a replacement ELF path."""
    root = pkg.parents[1]
    inputs = efi._inputs(root)
    proof, link, image = (work / f for f in ('console', 'firmware', 'image'))
    for d in (proof, link, image):
        d.mkdir()
    original = efi.supervisor(pkg)
    text, asm = efi.loader(root, link)
    console = console_io.native(root, proof, link, original, text)
    payload = bundle(console, system(root, work), work)
    pe = efi._coff(image, asm, payload)
    efi.check_pe(pe, text, payload)
    efi.require(efi._inputs(root) == inputs and efi.supervisor(pkg) == original,
                'supervisor or evidence changed during firmware link')
    return pe


def qemu(*, accelerated=False, keyboard=True, iommu=False, cores=16, xps=False):
    # Match the laptop by default. The acceptance suite also boots one
    # and two CPUs, an irregular topology and an over-capacity refusal.
    if type(cores) is not int or cores not in (1, 2, 6, 16, 17):
        raise ValueError('unsupported CPU topology')
    topology = '6,sockets=2,cores=3,threads=1' if cores == 6 else str(cores)
    if any(type(x) is not bool for x in (accelerated, keyboard, iommu, xps)):
        raise ValueError('unsupported machine')
    if xps and (cores != 16 or not accelerated):
        raise ValueError('the XPS layout needs 16 KVM processors')
    board = 'q35' if keyboard else 'q35,i8042=off'
    if xps:
        # Only 16 populated slots, not 71 CPUs. Keep memory above the
        # reference low-RAM ceiling out of reach of AllocateMaxAddress.
        topology = '1,maxcpus=71,sockets=1,cores=71,threads=1'
        board += f',max-ram-below-4g={ap_threads.XPS_LOW_MIB}M'
    argv = ['/usr/bin/qemu-system-x86_64', '-no-user-config', '-nodefaults', '-no-reboot',
            '-machine', board,
            '-accel', 'kvm' if accelerated else 'tcg,thread=single',
            '-cpu', 'host' if accelerated else 'max,tcg-cpuid=off',
            '-m', '2560', '-smp', topology, '-bios', firmware_boot.OVMF,
            '-nic', 'none', '-display', 'none', '-device', 'VGA',
            '-qmp', 'stdio', '-serial', 'file:boot.txt', '-debugcon', 'file:debug.bin',
            '-drive', 'file=probe.fat,format=raw,if=none,id=probe,readonly=on',
            '-device', 'virtio-blk-pci,drive=probe,bootindex=1']
    if xps:
        for aid in ap_threads.XPS_IDS[1:]:
            argv.extend(['-device', f'host-x86_64-cpu,apic-id={aid}'])
    if not keyboard:
        argv.extend(['-device', 'qemu-xhci,id=usb', '-device', 'usb-kbd,bus=usb.0'])
    if iommu:
        argv.extend(['-device', 'intel-iommu'])
    return argv


@contextmanager
def guest(work, image, *, paused=False, **options):
    """Private stdio QMP, read-only FAT and no host bindings. No fallback on failure."""
    argv = qemu(**options)
    if paused:
        argv.append('-S')  # The user starts the VM, not a keyboard macro.
    work.mkdir(mode=0o700)
    (work / 'Probe.efi').write_bytes(image)
    firmware_boot.media(work, image)
    media = work / 'probe.fat'
    before = sha256(media.read_bytes()).digest()
    env = dict(LC_ALL='C', PATH='/usr/bin:/bin', HOME=str(work), TMPDIR=str(work))
    # Use an anonymous RAM file, not a stream of multi-megabyte disk writes.
    with os.fdopen(os.memfd_create('form-display'), 'rb') as screen, \
            (work / 'qemu.log').open('xb') as err, subprocess.Popen(
                argv, cwd=work, env=env, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                stderr=err, pass_fds=(screen.fileno(),)) as child:
        try:
            monitor = native_boot.Monitor(child, work)
            monitor.screen_fd = screen.fileno()
            yield monitor
            monitor.limit = time.monotonic() + 5
            monitor.cmd('quit')
            efi.require(child.wait(5) == 0, 'guest exited unexpectedly')
        finally:
            if child.poll() is None:
                child.terminate()
                try:
                    child.wait(3)
                except subprocess.TimeoutExpired:
                    child.kill()
                    child.wait()
    efi.require(sha256(media.read_bytes()).digest() == before, 'read-only medium changed')
    efi.require((work / 'debug.bin').stat().st_size == 0, 'unexpected monitor output')


def frame(monitor):
    fd = monitor.screen_fd
    os.ftruncate(fd, 0)
    monitor.cmd('screendump', filename=f'/proc/self/fd/{fd}')
    size = os.fstat(fd).st_size
    efi.require(0 < size <= 28 << 20, 'unexpected display size')
    data = os.pread(fd, size, 0)
    text_screen.geometry(data)
    return data


def interactive(work, image, show):
    # Each session has its own QEMU, FAT and firmware state. Only the exact
    # in-memory PE is reused. A restart never accepts a path or a cached ELF.
    while True:
        with tempfile.TemporaryDirectory(dir=work) as directory:
            with guest(Path(directory) / 'live', image, accelerated=True, xps=True, paused=True) as monitor:
                if not show(monitor):
                    return


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--run', action='store_true', help='use the guest interactively (requires GTK3 and KVM)')
    args = parser.parse_args()
    if not os.access('/dev/kvm', os.R_OK | os.W_OK):
        parser.error('this guest requires access to KVM')
    if args.run:
        if __package__:
            from . import arch_window
        else:
            import arch_window
        arch_window.require_display()
    with tempfile.TemporaryDirectory(prefix='form-arch-', dir=os.getenv('JCODE_SCRATCH_DIR')) as directory:
        work = Path(directory).resolve()
        print('Building and checking a fresh Form supervisor. This can take tens of minutes.',
              file=sys.stderr, flush=True)
        pkg = guest_build.kernel_build(work)
        print('Checking the EFI link and packaging the Arch guest.', file=sys.stderr, flush=True)
        image = application(pkg, work)
        if args.run:
            interactive(work, image, arch_window.show)
        else:
            if __package__:
                from .test_arch_console import exercise
            else:
                from test_arch_console import exercise
            print(json.dumps(exercise(work, image), sort_keys=True))


if __name__ == '__main__':
    main()
