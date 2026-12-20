"""Cold-start the Form reset and dispatch path on a virtual Cortex-M55 only."""

import asyncio
from hashlib import sha256
import json
import os
from pathlib import Path
from random import randrange
import re
import struct
import tempfile

from image import build

RAM = 0x20000000
STACK = RAM + 0x8000
MAIL = struct.Struct('<8I')


def seed(request, peer):
    # Poison the entire private region, including the future completion cells.
    return MAIL.pack(request, peer, 0xdeadbeef, 0xfadedcab, 0xffffffff, 1, 0xabababab, 0xcdcdcdcd)


def check_result(before, after, registers):
    request, peer, _, _, _, _, guard0, guard1 = MAIL.unpack(before)
    selected = (peer or request) if request else 0
    if after != MAIL.pack(request, peer, request, selected, 0, 0, guard0, guard1):
        raise ValueError('wrong request, reset, dispatch or guard words')
    # The real caller has to regain control. A reply alone is not a return.
    if registers != (RAM, STACK, 0x49, 0x4a):
        raise ValueError('did not return to the waiting caller')


class Monitor:
    """Use private stdio. No emulated network, physical device or debug port."""

    def __init__(self, process):
        self.process = process

    async def receive(self):
        while line := await self.process.stdout.readline():
            reply = json.loads(line)
            if reply.get('event') in ('RESET', 'SHUTDOWN', 'GUEST_PANICKED'):
                raise ValueError(f'unexpected QEMU event: {reply}')
            if 'event' not in reply:
                return reply
        raise ValueError('QEMU exited before observation completed')

    async def command(self, name, **args):
        message = json.dumps({'execute': name, 'arguments': args})
        self.process.stdin.write((message + '\n').encode())
        await self.process.stdin.drain()
        reply = await self.receive()
        if 'return' not in reply:
            raise ValueError(f'{name}: {reply}')
        return reply['return']

    async def inspect(self, line):
        return await self.command('human-monitor-command', **{'command-line': line})

    async def read(self, base, size):
        dump = await self.inspect(f'xp /{size // 4}wx {base:#x}')
        words = re.findall(r'0x([0-9a-fA-F]{8})\b', dump)
        if len(words) * 4 != size:
            raise ValueError(f'incomplete QEMU readback at {base:#x}')
        return b''.join(struct.pack('<I', int(x, 16)) for x in words)

    async def registers(self):
        text = await self.inspect('info registers')
        regs = re.findall(r'\bR(1[2345])=([0-9a-fA-F]{8})\b', text)
        if [n for n, _ in regs] != ['12', '13', '14', '15']:
            raise ValueError('unexpected M55 register dump')
        return tuple(int(x, 16) for _, x in regs)

    async def observe(self, image, before):
        if 'QMP' not in await self.receive():
            raise ValueError('missing QEMU greeting')
        await self.command('qmp_capabilities')
        if (await self.registers())[1:] != (STACK, 0xffffffff, 0x40):
            raise ValueError('not at the reset vector')
        if await self.read(0, len(image)) != image or await self.read(RAM, MAIL.size) != before:
            raise ValueError('unexpected initial image or memory')
        while True:
            await self.command('cont')
            await asyncio.sleep(0.01)
            await self.command('stop')
            registers = await self.registers()
            if registers[-1] == 0x4c:
                raise ValueError('entered fault trap')
            if registers[-1] == 0x4a:
                break
        check_result(before, await self.read(RAM, MAIL.size), registers)
        if await self.read(0, len(image)) != image:
            raise ValueError('image changed during boot')


async def boot(work, image, before, timeout=5):
    (work / 'mail.bin').write_bytes(before)
    (work / 'boot.bin').write_bytes(image)
    qemu = os.environ.get('QEMU', 'qemu-system-arm')
    if os.sep in qemu:
        qemu = os.path.abspath(qemu)
    proc = await asyncio.create_subprocess_exec(
        qemu, '-M', 'mps3-an547', '-accel', 'tcg', '-display', 'none', '-monitor', 'none',
        '-qmp', 'stdio', '-serial', 'none', '-nic', 'none', '-no-reboot', '-S',
        '-kernel', 'boot.bin', '-device', f'loader,file=mail.bin,addr={RAM:#x},force-raw=on',
        cwd=work, stdin=asyncio.subprocess.PIPE, stdout=asyncio.subprocess.PIPE,
        stderr=asyncio.subprocess.PIPE)
    try:
        await asyncio.wait_for(Monitor(proc).observe(image, before), timeout)
    except (ValueError, BrokenPipeError, ConnectionResetError) as exc:
        if proc.returncode is not None:
            raise ValueError((await proc.stderr.read()).decode()) from exc
        raise
    finally:
        if proc.returncode is None:
            proc.kill()
        await proc.communicate()


async def main():
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as directory:
        work = Path(directory)
        image = build(work)
        print(f'Form M55: {len(image)} checked bytes, sha256 {sha256(image).hexdigest()}')
        request = randrange(1, 2**30)
        peer = request | 0x80000000
        for name, a, b in [('no request', 0, peer), ('local', request, 0),
                           ('peer', request + 1, peer), ('new cold start', peer, 0)]:
            await boot(work, image, seed(a, b))
            print(f'PASS {name}: cleared workspace, checked result and guards, returned')
        print('QEMU RAM only. No physical boot, persistence or recovery claim.')


if __name__ == '__main__':
    asyncio.run(main())
