"""Check the same Form startup and inputs in QEMU and a second, stepped CPU model."""

import asyncio
from hashlib import sha256
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

from image import HERE, build
from run import boot, check_result, RAM, seed, STACK


def snapshot(name):
    return f"""dump_file 0x20000000 32 $ORIGIN/{name}.ram
python "System.IO.File.WriteAllText(System.Environment.GetEnvironmentVariable('M55_OUT') + '/{name}.reg', ' '.join(str(self.Machine['sysbus.cpu'].GetRegister(i)) for i in range(12,16)))"
"""


def step(work, image, before, remaining):
    # 2 caller instructions, 12 setup, 4 iterations of 8, final CMP/BEQ.
    # Observe the zeroed slots *before* either dispatch store can hide them.
    shutil.copyfile(HERE / 'core.repl', work / 'core.repl')
    (work / 'boot.bin').write_bytes(image)
    (work / 'seed.bin').write_bytes(before)
    (work / 'trial.resc').write_text(f'''mach create
machine LoadPlatformDescription $ORIGIN/core.repl
sysbus LoadBinary $ORIGIN/boot.bin 0x0
sysbus LoadBinary $ORIGIN/seed.bin 0x20000000
cpu VectorTableOffset 0x0
dump_file 0x0 {len(image)} $ORIGIN/initial.bin
dump_file 0x20000000 32 $ORIGIN/initial.ram
cpu Step 48
{snapshot('cleared')}cpu Step {remaining}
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

    def registers(name):
        return tuple(int(x, 0) for x in (work / name).read_text().split())

    if registers('cleared.reg') != (RAM, STACK, 0x49, 0x7c):
        raise ValueError('not at the end of KernelReset')
    if (work / 'cleared.ram').read_bytes() != before[:8] + bytes(16) + before[24:]:
        raise ValueError('KernelReset did not clear exactly the private words')
    check_result(before, (work / 'returned.ram').read_bytes(), registers('returned.reg'))


def main():
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as directory:
        work = Path(directory)
        image = build(work)
        print(f'Form M55: {len(image)} bytes, sha256 {sha256(image).hexdigest()}')
        # Remaining instructions from row 11 up to and including the caller WFI.
        for name, request, peer, remaining in [('empty', 0, 17, 13), ('local', 37, 0, 19),
                                               ('peer', 41, 0xffffffff, 20)]:
            before = seed(request, peer)
            asyncio.run(boot(work, image, before))
            case = work / name
            case.mkdir()
            step(case, image, before, remaining)
            print(f'PASS {name}: QEMU and Renode returned, checked reset at PC 0x7c in Renode')


if __name__ == '__main__':
    main()
