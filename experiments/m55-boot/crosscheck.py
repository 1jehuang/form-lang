"""Check the same Form startup and inputs in QEMU and a second, stepped CPU model."""

import asyncio
from hashlib import sha256
import os
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile

from image import HERE, build
from run import boot, check_result, MAIL, RAM, seed, STACK


# Renode IronPython. Start after the caller's MOV and BL, stop on first return
# or after the longest body path. Record r0..r15, instruction count, code, RAM.
IMAGE_SIZE = 180
FRAME = struct.Struct(f'<17I{IMAGE_SIZE}s{MAIL.size}s')
OBSERVER = f'''import System
cpu = self.Machine['sysbus.cpu']
bus = self.Machine['sysbus']
root = System.Environment.GetEnvironmentVariable('M55_OUT')
out = System.IO.BinaryWriter(System.IO.File.Create(root + '/trace.bin'))
try:
    for step in range(66):
        if step:
            cpu.Step(1)
        regs = [cpu.GetRegister(i).RawValue for i in range(16)]
        for value in regs + [cpu.ExecutedInstructions]:
            out.Write(System.UInt32(value))
        out.Write(bus.ReadBytes(0, {IMAGE_SIZE}))
        out.Write(bus.ReadBytes({RAM}, {MAIL.size}))
        if regs[15] == 0x48:
            break
finally:
    out.Close()
'''


def body_pcs(request, peer):
    """Expected Thumb instruction starts through BX LR, independent of the encoder."""
    setup = tuple(range(0x50, 0x68, 2))
    clear = (0x68, 0x6a, 0x6c, 0x70, 0x72, 0x74, 0x76, 0x78)
    path = setup + clear * 4 + (0x68, 0x6a, 0x7c, 0x7e, 0x80, 0x82, 0x84, 0x86,
                                0x88, 0x8c, 0x8e, 0x90, 0x92)
    if request:
        path += (0x94, 0x98, 0x9c, 0x9e)
        path += (0xa0, 0xa4, 0xac) if peer else (0xa8, 0xac)
    return path + (0xb0,)


def check_trace(image, before, raw):
    words = list(MAIL.unpack(before))
    request, peer = words[:2]
    pcs = body_pcs(request, peer) + (0x48,)
    if len(raw) != len(pcs) * FRAME.size:
        raise ValueError('missing, extra or partial Renode frame')
    frames = list(FRAME.iter_unpack(raw))

    # Initial r0..r11 are unconstrained. From then on, even a transient
    # change to a counter or comparison input would invalidate the path.
    regs = list(frames[0][:12])
    setup = {0x50: (0, 2), 0x54: (1, 4), 0x58: (4, 1), 0x5c: (5, 0), 0x60: (6, 4),
             0x64: (7, 2), 0x7c: (0, 2), 0x80: (1, 1), 0x84: (2, 0), 0x8c: (3, 3)}

    # Access evidence is register operands and effects, not a bus trace.
    # Each access uses r12 + 4 * r[index]: check index register, word number,
    # destination/source register and (for stores) the value before the step.
    loads = {0x88: (2, 0, 2), 0x98: (1, 1, 4)}
    stores = {0x94: (0, 2, 2, request), 0xa0: (3, 3, 4, peer), 0xa8: (3, 3, 2, request)}
    next_clear = 2
    for i, (pc, frame) in enumerate(zip(pcs, frames, strict=True)):
        count, code, ram = frame[16:]
        if count != i + 2:
            raise ValueError(f'step {i}: expected instruction counter {i + 2}, got {count}')
        if frame[12:16] != (RAM, STACK, 0x49, pc):
            raise ValueError(f'step {i}: wrong r12/sp/lr/pc at expected PC {pc:#x}: {frame[12:16]}')
        if code != image:
            raise ValueError(f'step {i}: Renode image mismatch')
        if pc == 0x7c and ram != before[:8] + bytes(16) + before[24:]:
            raise ValueError('KernelReset did not clear exactly the private words')
        if ram != MAIL.pack(*words):
            raise ValueError(f'step {i}: wrong write effect or unexpected RAM change')
        if pc in loads:
            index, word, dest = loads[pc]
            if frame[index] != word or frames[i + 1][dest] != words[word]:
                raise ValueError(f'step {i}: wrong load address or result')
        elif pc == 0x6c or pc in stores:
            if pc == 0x6c:
                index, word, source, value = 7, next_clear, 5, 0
                next_clear += 1
            else:
                index, word, source, value = stores[pc]
            if frame[index] != word or frame[source] != value:
                raise ValueError(f'step {i}: wrong store address or value')
            words[word] = value

        if frame[:12] != tuple(regs):
            raise ValueError(f'step {i}: unexpected register state at PC {pc:#x}')
        if pc in setup:
            reg, value = setup[pc]
            regs[reg] = value
        elif pc == 0x70:
            regs[7] = next_clear
        elif pc == 0x74:
            regs[6] = 6 - next_clear
        elif pc in loads:
            _, word, dest = loads[pc]
            regs[dest] = words[word]
    return len(frames) - 1


def snapshot(name):
    return f"""dump_file 0x20000000 32 $ORIGIN/{name}.ram
python "System.IO.File.WriteAllText(System.Environment.GetEnvironmentVariable('M55_OUT') + '/{name}.reg', ' '.join(str(self.Machine['sysbus.cpu'].GetRegister(i)) for i in range(12,16)))"
"""


def step(work, image, before):
    shutil.copyfile(HERE / 'core.repl', work / 'core.repl')
    (work / 'boot.bin').write_bytes(image)
    (work / 'seed.bin').write_bytes(before)
    (work / 'observe.py').write_text(OBSERVER)
    (work / 'trial.resc').write_text(f'''mach create
machine LoadPlatformDescription $ORIGIN/core.repl
sysbus LoadBinary $ORIGIN/boot.bin 0x0
sysbus LoadBinary $ORIGIN/seed.bin 0x20000000
cpu VectorTableOffset 0x0
dump_file 0x0 {len(image)} $ORIGIN/initial.bin
dump_file 0x20000000 32 $ORIGIN/initial.ram
cpu Step 2
python "execfile(System.Environment.GetEnvironmentVariable('M55_OUT') + '/observe.py', dict(self=self))"
cpu Step 1
{snapshot('returned')}dump_file 0x0 {len(image)} $ORIGIN/final.bin
''')
    renode = os.environ.get('RENODE', 'renode')
    if os.sep in renode:
        renode = os.path.abspath(renode)
    result = subprocess.run([renode, '--disable-gui', '--port', '-1', '--plain',
                             'trial.resc', '-e', 'quit'], cwd=work, timeout=20,
                            stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            env=dict(os.environ, HOME=str(work), TMPDIR=str(work), M55_OUT=str(work),
                                     DOTNET_CLI_TELEMETRY_OPTOUT='1'), text=True)
    if result.returncode or '[ERROR]' in result.stdout or not (work / 'final.bin').exists():
        raise ValueError(result.stdout[-1000:])
    if any((work / name).read_bytes() != image for name in ('initial.bin', 'final.bin')):
        raise ValueError('Renode image mismatch')
    if (work / 'initial.ram').read_bytes() != before:
        raise ValueError('Renode initial data mismatch')

    count = check_trace(image, before, (work / 'trace.bin').read_bytes())
    registers = tuple(int(x, 0) for x in (work / 'returned.reg').read_text().split())
    check_result(before, (work / 'returned.ram').read_bytes(), registers)
    return count


def main():
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as directory:
        work = Path(directory)
        image = build(work)
        print(f'Form M55: {len(image)} bytes, sha256 {sha256(image).hexdigest()}')
        for name, request, peer in [('empty', 0, 17), ('local', 37, 0), ('peer', 41, 0xffffffff)]:
            before = seed(request, peer)
            asyncio.run(boot(work, image, before))
            case = work / name
            case.mkdir()
            count = step(case, image, before)
            print(f'PASS {name}: QEMU and Renode returned, Renode checked {count} body instructions, '
                  'access operands, RAM effects and reset at PC 0x7c')


if __name__ == '__main__':
    main()
