"""Standalone TCG. Only anonymous stdin/stdout pipes carry serial bytes."""
import select
import subprocess as sp
import sys
from pathlib import Path

build = Path(sys.argv[1])
fixture = Path(__file__).resolve().with_name('fixture.S')


def assemble():
    sp.run(['as', '--32', '-o', 'fixture.o', fixture], cwd=build, check=True)
    sp.run(['ld', '-m', 'elf_i386', '-Ttext=0x100000', '-e', '_start',
            '-o', 'fixture.elf', 'fixture.o'], cwd=build, check=True)


def boot(name, data, status, count, echo=b''):
    cmd = ['qemu-system-x86_64', '-machine', 'pc,accel=tcg', '-m', '16M', '-smp', '1',
           '-nodefaults', '-no-user-config', '-display', 'none', '-monitor', 'none',
           '-nic', 'none', '-no-reboot', '-kernel', 'fixture.elf',
           '-chardev', 'stdio,id=uart,signal=off', '-serial', 'chardev:uart',
           '-device', 'isa-debug-exit,iobase=0xf4,iosize=4']
    with sp.Popen(cmd, cwd=build, stdin=sp.PIPE, stdout=sp.PIPE) as p:
        try:
            if not select.select([p.stdout], [], [], 8)[0] or p.stdout.read(1) != b'\xa5':
                raise RuntimeError(f'{name}: no ready marker')
            p.stdin.write(data)
            p.stdin.flush()  # keep open: guest must time out independently of EOF
            code = p.wait(timeout=10)
            reply = p.stdout.read()
            expected = bytes([status]) + count.to_bytes(2, 'little') + echo
            if code != 33 or reply != expected:
                raise RuntimeError(f'{name}: exit={code}, {reply!r} != {expected!r}')
        finally:
            if p.poll() is None:
                p.kill()
    print('PASS', name)


assemble()
for msg in [b'', b'\0', b'\xff\0\r\n\x03\x11\x13\x7f\x80', bytes(range(256))]:
    boot(f'exact {len(msg)} bytes', len(msg).to_bytes(2, 'little') + msg, 1, len(msg), msg)
boot('trailing input', b'\x01\0Xjunk', 1, 1, b'X')
boot('idle', b'', 0, 0)
boot('short header', b'\xff', 0, 0)
boot('short payload', b'\x04\0\0\xff', 0, 2)
boot('257 rejected', b'\x01\x01', 3, 0)
boot('65535 rejected', b'\xff\xff', 3, 0)
# Inject OE at the LSR sample site (same instruction length, OR instead of AND).
rx = build / 'rx.bin'
b = rx.read_bytes()
needle = bytes.fromhex('ec 25 9f 00 00 00')
if b.count(needle) != 1:
    raise RuntimeError('unexpected LSR lowering')
rx.write_bytes(b.replace(needle, bytes.fromhex('ec 0d 02 00 00 00')))
assemble()
boot('injected line error', b'', 2, 0)
