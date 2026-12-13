"""Minimal emulated device profile for paired.boot's sealed kernel descriptor."""


def command(elf):
    # A PC chipset includes ISA DMA and IDE even with -nodefaults. microvm
    # leaves empty virtio transports, not endpoints. Disable ACPI together
    # with fw_cfg DMA: QEMU's ACPI table setup requires the latter.
    return [
        'qemu-system-x86_64', '-no-user-config', '-nodefaults',
        '-machine', 'microvm,acpi=off,pcie=off,usb=off,pic=off,pit=off,rtc=off',
        '-global', 'fw_cfg_io.dma_enabled=off',
        '-accel', 'tcg', '-smp', '1', '-m', '32M',
        '-display', 'none', '-monitor', 'none', '-serial', 'stdio',
        '-nic', 'none', '-no-reboot',
        '-device', 'isa-debug-exit,iobase=0xf4,iosize=4',
        '-kernel', str(elf),
    ]
