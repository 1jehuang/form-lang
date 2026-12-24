"""Dev only: python3 scripts/kernel/test_linux_events.py ABI_DIR [CHECKER]."""
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
LAUNCHER = 'Run,Bind,Tree,Watch,Monitor,Rtc,Console,Burst,Stream,Relay,Vcpu,Seal,Pack'


def main(abi, checker):
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        scripts = root / 'scripts/kernel'
        scripts.mkdir(parents=True)
        (root / 'FormLang').symlink_to(ROOT / 'FormLang')
        (root / 'form').symlink_to(checker.resolve())
        gate = scripts / 'check-linux-events.sh'
        adapter = scripts / 'LinuxEvents.awk'
        for path in (gate, adapter):
            shutil.copy(HERE / path.name, path)
        pristine = adapter.read_text()
        pins = gate.read_text().split("<<'PINS'\n")[1].split('\nPINS')[0]
        args = []
        for line in pins.splitlines():
            names = line.split()[0]
            file = {LAUNCHER: 'form-kernel', 'Seal': 'seal', 'Pack': 'pack'}.get(names, names)
            args.extend([abi / file, names])
        if len(args) != 72:
            raise ValueError('expected all 36 host images')

        def run(label, inputs, accept=False):
            start = time.monotonic()
            result = subprocess.run(['bash', gate, *inputs], capture_output=True, text=True)
            print(f'{label}: {time.monotonic()-start:.3f}s', result.stdout.strip())
            if (result.returncode == 0) != accept:
                raise RuntimeError(label + ': ' + result.stderr)

        run('positive', args, True)
        image = root / 'Build'
        pair = [image, 'Build']
        run('missing', pair)
        data = bytearray((abi / 'Build').read_bytes())
        data[0x100c] ^= 1  # valid mov immediate, stale syscall number
        image.write_bytes(data)
        run('stale', pair)
        data[0x100c] ^= 1
        data[0x1004:0x1008] = (1).to_bytes(4, 'little')  # inside next mov
        image.write_bytes(data)
        run('bad direct edge', pair)
        shutil.copy(abi / 'Build', image)
        adapter.write_text(pristine.replace('p+=8', 'p+=4'))
        run('wrong width', pair)
        adapter.write_text(pristine.replace('print "theorem traffic_" t (k', 'print "theorem missing_" t (k'))
        run('missing evidence', pair)
        adapter.write_text(pristine)
        run('restored', args, True)


if __name__ == '__main__':
    main(Path(sys.argv[1]), Path(sys.argv[2]) if len(sys.argv) > 2 else ROOT / 'form')
