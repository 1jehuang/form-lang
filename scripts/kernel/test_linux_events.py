"""Dev only: python3 scripts/kernel/test_linux_events.py ABI_DIR [CHECKER]."""
from pathlib import Path
import hashlib
import shutil
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
LAUNCHER = 'Run,RunOptions,Bind,Tree,Watch,Monitor,Rtc,Console,Burst,Stream,Relay,Vcpu,Seal,Pack,BankMatch,BankCut,BankClean,BankHost,PortProbe,PortReceive,PortQueue,PortDrive,Port,PortCount,BankMap,BankCpu,BankTurn,BankIO,BankDrive,HostFilter,PeerBoot,Vault,BankVolume,Egress,HostFork,PeerWorker,PeerReturn,PeerFloat,Portal,Peer,Policy,PeerSites,ImageSource'


def main(abi, checker):
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        scripts = root / 'scripts/kernel'
        scripts.mkdir(parents=True)
        (root / 'FormLang').symlink_to(ROOT / 'FormLang')
        (root / 'form').symlink_to(checker.resolve())
        (root / 'bootstrap').mkdir()
        (root / 'bootstrap/host.txt').symlink_to(ROOT / 'bootstrap/host.txt')
        gate = scripts / 'check-linux-events.sh'
        adapter = scripts / 'LinuxEvents.awk'
        sites = scripts / 'LinuxSites.awk'
        rows = scripts / 'LinuxRows.awk'
        for path in (gate, adapter, sites, rows):
            shutil.copy(HERE / path.name, path)
        for source in [*HERE.glob('*.form'), HERE / 'machine', HERE / 'check-image.sh',
                       HERE / 'tenant', HERE / 'check-work.sh', HERE / 'check-effects.sh',
                       HERE / 'recipes', HERE / 'check-recipes.sh', HERE / 'check-builder.sh',
                       *HERE.glob('*.awk')]:
            target = scripts / source.name
            if not target.exists():
                target.symlink_to(source)
        pristine = adapter.read_text()
        pins = gate.read_text().split("<<'PINS'\n")[1].split('\nPINS')[0]
        args = []
        for line in pins.splitlines():
            names = line.split()[0]
            file = {LAUNCHER: 'form-kernel', 'Seal,PeerSites': 'seal',
                    'Pack,ImageSource': 'pack', 'BuildHost,Build': 'Build'}.get(names, names)
            args.extend([abi / file, names])
        if len(args) != 84 or len(set(args[1::2])) != 42:
            raise ValueError('expected all 42 distinct host images')

        def run(label, inputs, accept=False, diagnostic=None):
            start = time.monotonic()
            result = subprocess.run(['bash', gate, *inputs], capture_output=True, text=True)
            print(f'{label}: {time.monotonic()-start:.3f}s', result.stdout.strip())
            if (result.returncode == 0) != accept or (diagnostic and diagnostic not in result.stderr):
                raise RuntimeError(label + ': ' + result.stderr)

        snapshot = root / 'launcher.map'
        request = ['--launcher', snapshot]
        launch = [abi / 'form-kernel', LAUNCHER]
        run('positive', request + args, True)
        header = snapshot.read_text().splitlines()[0].split()
        work = abi / 'form-kernel.host.work'
        if header != ['form-model', '1', hashlib.sha256(launch[0].read_bytes()).hexdigest(),
                      hashlib.sha256(work.read_bytes()).hexdigest()]:
            raise RuntimeError('wrong launcher map')
        snapshot.write_bytes(b'keep')
        run('existing launcher output', request + launch)
        if snapshot.read_bytes() != b'keep':
            raise RuntimeError('launcher output clobbered')
        snapshot.unlink()
        snapshot.symlink_to(root / 'absent')
        run('dangling launcher output', request + launch)
        if not snapshot.is_symlink() or snapshot.exists():
            raise RuntimeError('launcher symlink followed or replaced')
        snapshot.unlink()
        fake = root / 'form-kernel'
        shutil.copy(launch[0], fake)
        run('missing launcher ledger', request + [fake, LAUNCHER])
        stale = root / 'form-kernel.host.work'
        stale.write_bytes(work.read_bytes() + b'\n')
        run('stale launcher ledger', request + [fake, LAUNCHER], diagnostic='stale launcher work')
        stale.unlink()
        stale.symlink_to(work.resolve())
        run('symlink launcher ledger', request + [fake, LAUNCHER])
        run('no launcher image', request + [abi / 'Build', 'BuildHost,Build'])
        run('unknown image', request + [abi / 'Build', 'Unknown'])
        if snapshot.exists() or snapshot.is_symlink():
            raise RuntimeError('published invalid launcher map')
        image = root / 'Build'
        pair = [image, 'BuildHost,Build']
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
        run('old builder group', [image, 'Build'])
        run('missing builder ledger', pair)
        ledger = root / 'Build.work'
        ledger.symlink_to((abi / 'Build.work').resolve())
        run('symlink builder ledger', pair)
        ledger.unlink()
        ledger.write_bytes(work.read_bytes())
        run('foreign builder ledger', pair, diagnostic='stale builder work')
        shutil.copy(abi / 'Build.work', ledger)
        dest = root / 'Build.model'
        request = ['--builder', dest]
        run('wrong builder model source', request + launch)
        run('builder model', request + pair, True)
        if dest.read_bytes() != (abi / 'Build.model').read_bytes():
            raise RuntimeError('wrong builder model')
        original = dest.read_bytes()
        run('existing builder output', request + pair)
        if dest.read_bytes() != original:
            raise RuntimeError('builder output clobbered')

        # Use a real compact probe for reconstruction errors. The builder,
        # like the launcher, takes its partition from the authenticated
        # compiler ledger, not from the compact probe's capture indices.
        probe = [abi / 'BuildBench', 'BuildBench']

        def mutate(label, path, old, new, diagnostic):
            original = path.read_text()
            if original.count(old) != 1:
                raise ValueError('missing or ambiguous mutation: ' + label)
            path.write_text(original.replace(old, new))
            run(label, probe, diagnostic=diagnostic)
            path.write_text(original)

        mutate('operand', sites, 'code,t,arg,', 'code,t,(arg=="-" ? "abcdef" : arg),', 'operands:')
        mutate('split', rows, 'limit[i],', '(i==1 ? address[i]+2 : limit[i]),',
               'LinuxSites: split instruction')
        # Separating the result save from its call leaves the same bytes,
        # but a free-standing writeback is not a valid source statement.
        mutate('detached capture', rows, 'offset--', 'offset+=0', 'recipe: no derivation for m')
        mutate('gap', sites, 'print a,"-",', 'if (++rawSeen>1) print a,"-",',
               'check-model: unmapped text byte')
        adapter.write_text(pristine.replace('p+=8', 'p+=4'))
        run('wrong width', pair)
        adapter.write_text(pristine.replace('print "theorem traffic_" t (k', 'print "theorem missing_" t (k'))
        run('missing evidence', pair)
        adapter.write_text(pristine)
        run('restored', args, True)


if __name__ == '__main__':
    main(Path(sys.argv[1]), Path(sys.argv[2]) if len(sys.argv) > 2 else ROOT / 'form')
