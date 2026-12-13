"""Minimal emulated device profile for paired.boot's sealed kernel descriptor."""


def command(elf):
    # A PC chipset includes ISA DMA and IDE even with -nodefaults. microvm
    # leaves empty virtio transports, not endpoints. Disable ACPI together
    # with fw_cfg DMA: QEMU's ACPI table setup requires the latter.
    # Keep PIT + both legacy PICs. The local APIC blocks the legacy IRQ0
    # path in this profile; formboot/test.sh exercises a real spinner.
    return [
        'qemu-system-x86_64', '-no-user-config', '-nodefaults',
        '-machine', 'microvm,acpi=off,pcie=off,usb=off,pic=on,pit=on,rtc=off,mem-merge=off,dump-guest-core=off',
        '-global', 'fw_cfg_io.dma_enabled=off',
        '-cpu', 'qemu64,-apic', '-accel', 'tcg', '-icount', 'shift=5,sleep=off', '-smp', '1', '-m', '32M',
        '-display', 'none', '-monitor', 'none', '-serial', 'stdio',
        '-nic', 'none', '-no-reboot',
        '-device', 'isa-debug-exit,iobase=0xf4,iosize=4',
        '-kernel', str(elf),
    ]


if __name__ == '__main__':
    # Internal test driver. Paired guest admission always uses paired.boot.
    import os
    import sys
    if len(sys.argv) != 2:
        raise SystemExit('expected one fixture ELF')
    args = command(sys.argv[1])
    os.execvp(args[0], args)
