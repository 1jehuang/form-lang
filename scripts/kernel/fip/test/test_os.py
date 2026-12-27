"""Exercise real Form OS publication, installations, boot and isolation failures."""
import argparse
import hashlib
from pathlib import Path
import shutil
import subprocess
import tempfile


FIP = Path(__file__).resolve().parents[1]
BIN = FIP.parents[2] / '.lake/serverless'
FILES = ('form-kernel', 'form-kernel.host.work', 'form-kernel.host.model', 'form-kernel.elf', 'form-kernel.work', 'form-kernel.model',
         'form-fip', 'form-fip.work', 'form-fip.model')
INSTALL = FIP / 'install.sh'
TITLE = ('stage=title', FIP / 'initial',
         '0b3132069396adb70975c90a63f1c0a232776c7f5e08912dfac4c554db2872bf')
REDACT = ('tool=redact', FIP / 'redact',
          'fb8c8fdde20b44dce03cca54f803a7f0e572792332e19c48b5b03576d9bdda67')
KEYPAD = ('keys=keypad', FIP / 'keypad',
          '38d640bc18ef905517057304190d7d9b33c1b913a5e979a89d52975b7fcc6004')
FIXTURE = ('reply=fixture', FIP / 'test/dishonest',
           '063ff90069d7b5e6fcc0eb37e531da46466260763fc934abf9fb4ed67f382dfd')


def run(cmd, data=b'', out=b'', code=0, error=b''):
    result = subprocess.run(cmd, input=data, capture_output=True, timeout=180)
    if (result.returncode != code or (out is not None and result.stdout != out)
            or (error not in result.stderr if error else result.stderr)):
        raise AssertionError((cmd, result.returncode, code, result.stderr[-500:],
                              len(result.stdout), result.stdout[:50], (out or b'')[:50]))
    return result.stdout


def digest(directory, names):
    lines = (hashlib.sha256((directory / name).read_bytes()).hexdigest() + '  ' + name + '\n'
             for name in names)
    return hashlib.sha256(''.join(lines).encode()).hexdigest()


def check(path, labels):
    boot = path / 'form-os'
    receipt = run([boot, 'check'], out=None)
    if not receipt.startswith(('Form OS image OK: ' + digest(path, FILES) + '\n').encode()):
        raise AssertionError(receipt)
    run([boot, 'list'], out=b'run: relay upper lower rot13 mask ' + labels + b'\n')
    return receipt


def integrity(work):
    d = work / 'seal'
    d.mkdir()
    for name in (*FILES, 'form-os'):
        shutil.copy2(BIN / name, d)
    for name in FILES:
        # Keep the trusted script unchanged. Do not run any altered file.
        target = d / name
        with target.open('ab') as f:
            f.write(b'changed')
        run([d / 'form-os', 'check'], code=126, error=b'image mismatch')
        target.unlink()
        run([d / 'form-os', 'check'], code=126, error=b'missing or indirect')
        target.symlink_to(BIN / name)
        run([d / 'form-os', 'check'], code=126, error=b'missing or indirect')
        target.unlink()
        shutil.copy2(BIN / name, d)


def freshness(work, original):
    root = work / 'private checkout'
    image = root / '.lake/serverless'
    image.mkdir(parents=True)
    for name in (*FILES, 'form-os'):
        shutil.copy2(BIN / name, image)
    checkout = FIP.parents[2]
    shutil.copy2(checkout / 'form', root)
    for folder in ('bootstrap', 'FormLang', 'scripts/kernel', 'scripts/kprint'):
        shutil.copytree(checkout / folder, root / folder, symlinks=True)

    command = [image / 'form-os', 'check']
    if b'(checkout matched)' not in original:
        raise AssertionError(original)
    run(command, out=original)
    portable = original.replace(b'(checkout matched)', b'(portable artifact; no checkout checked)')
    run([work / 'seal/form-os', 'check'], out=portable)

    kernel = root / 'scripts/kernel'
    model = (root / 'FormLang/ModelIndex.form').read_text().split()[1]
    for target in (root / 'form', root / 'bootstrap/compile.form',
                   kernel / 'Architecture.form', kernel / 'Entry.form',
                   kernel / 'RightsPolicy.form', kernel / 'BuilderProfile.form',
                   kernel / 'Build.form', kernel / 'tenant/BanksProfile.form',
                   kernel / 'recipes/RecipeMemory.form', root / 'FormLang/BitVec.form',
                   root / 'FormLang/Lease.form', root / 'FormLang/CapabilityAdd.form',
                   root / 'FormLang/Invariant.form', root / 'FormLang/SystemInvariant.form',
                   kernel / 'LoanSafety.form', kernel / 'access/AccessLoanRam.form',
                   kernel / 'access/Induction.awk', kernel / 'access/Prelude.awk',
                   kernel / 'access/AccessInstalled.form', kernel / 'access/Install.awk',
                   kernel / 'access/AccessClients.form', kernel / 'access/AccessCall.form',
                   kernel / 'access/inputs.sha256', kernel / 'access/check.sh',
                   kernel / 'Task.form', kernel / 'ScheduleFlow.form', kernel / 'HandoffFlow.form',
                   kernel / 'TaskFlow.form', kernel / 'access/CursorService.form',
                   kernel / 'access/SweepDelivery.form', kernel / 'access/SweepLink.awk',
                   min((kernel / 'machine').glob('*Law.form')),
                   root / f'FormLang/{model}.form', kernel / 'fip/FpMain.form',
                   kernel / 'fip/FipProfile.form', kernel / 'fip/worker.py',
                   kernel / 'tenant/SoloPipe.form', kernel / 'tenant/SoloRoute.form',
                   kernel / 'tenant/SoloBoot.form', kernel / 'tenant/SoloBootPolicy.form',
                   kernel / 'tenant/SoloJoin.form', kernel / 'tenant/solo-cuts.awk',
                   kernel / 'tenant/SoloSelect.form', kernel / 'tenant/SoloOption.form'):
        # A same-byte symlink must fail independently of the digest check.
        saved = work / 'saved input'
        target.rename(saved)
        run(command, code=126, error=b'checkout no longer matches')
        target.symlink_to(saved.resolve())
        run(command, code=126, error=b'checkout no longer matches')
        target.unlink()
        target.write_bytes(saved.read_bytes() + b'changed')
        run(command, code=126, error=b'checkout no longer matches')
        if target.name == 'Architecture.form':
            # A deployment must check the actual checkout, not just the
            # bit-identical but detached staging copy it is about to install.
            dest = work / 'stale'
            run([kernel / 'fip/install.sh', dest, *TITLE], code=126,
                error=b'checkout no longer matches')
            if dest.exists() or any(work.glob('.install.*')):
                raise AssertionError('installed a stale kernel')
        saved.replace(target)
        run(command, out=original)


def deploy(work):
    catalog = b'stage first keys\ncall: counter'
    original = check(BIN, catalog)
    integrity(work)
    freshness(work, original)
    d = work / 'custom programs'
    run([INSTALL, d, *REDACT, *KEYPAD, *TITLE, *FIXTURE], out=None)
    labels = b'title redact keypad\ncall: fixture'
    approved = check(d, labels)
    if approved == original or digest(BIN, FILES[:4]) != digest(d, FILES[:4]):
        raise AssertionError('deployment must change the group, not the kernel')
    run([INSTALL, d, *TITLE], code=1, error=b'new directory')
    refused = work / 'refused'

    def refuse(error, *options):
        run([INSTALL, refused, *options], out=None, code=1, error=error)
        if refused.exists() or any(work.glob('.install.*')):
            raise AssertionError('published an unapproved or partial image')

    refuse(b'digest mismatch', *TITLE[:2], '0' * 64)
    refuse(b'duplicate slot', *TITLE, *TITLE)
    refuse(b'reserved application name', 'tool=linux', *REDACT[1:])
    refuse(b'reserved application name', 'tool=worker', *REDACT[1:])
    refuse(b'reserved application name', 'tool=counter', *REDACT[1:])
    refuse(b'invalid application name', 'tool=../invalid', *REDACT[1:])
    refuse(b'reserved application name', 'tool=title', *REDACT[1:], *TITLE)
    refuse(b'unknown package slot', 'runtime=test', *KEYPAD[1:])
    # A new operator-approved digest cannot expand a service's authority.
    package = work / 'package'
    shutil.copytree(FIXTURE[1], package)
    profile = package / 'Reply.profile'
    names = ('AppReply.form', 'ReplyProof.form', 'Reply.profile')
    for bad in ('fipNew', 'fipReject', 'fipInput', 'fpCurrent'):
        profile.write_text((FIXTURE[1] / profile.name).read_text().replace('fipHeld', bad))
        refuse(b'forbidden callee', FIXTURE[0], package, digest(package, names))
    proof = package / 'ReplyProof.form'
    proof.unlink()
    proof.symlink_to(FIXTURE[1] / proof.name)
    refuse(b'expected regular', FIXTURE[0], package, digest(package, names))
    if check(BIN, catalog) != original or check(d, labels) != approved:
        raise AssertionError('an unsuccessful deployment changed a good image')
    return d


def routing(custom):
    boot = BIN / 'form-os'
    for args in (['/usr/bin/cat'], ['run', '/bin/fip'], ['--elf', '/foo', '/usr/bin/cat'],
                 ['call'], ['call', 'stage'], ['call', 'counter', 'counter'], ['counter'],
                 ['upper'] * 7, ['0:keys'], ['5:first'], ['2:3:relay'], ['2:'],
                 ['linux', '--', 'cat'], ['linux', '--file', '/bin/fip', '/usr/bin/cat',
                                         '--', '/bin/sh']):
        run([boot, *args], b'not executable', code=64, error=b'form-os:')
    for args in (['stage'], ['keys'], ['first'], ['call', 'counter']):
        run([custom / 'form-os', *args], code=64, error=b'unknown')
    # The guest entry independently enforces the grammar without its adapter.
    for args in (['call', '/usr/bin/cat'], ['call', 'counter', 'x'], ['call', '0:counter'],
                 ['4:call', 'counter'], ['call', '5:counter'], ['4:keys', '1:'],
                 ['1:1:keys'], ['4:counter'], ['123:upper'], ['upper', 'firstx']):
        run([BIN / 'form-fip', *args], b'no output', code=64)


def boot_trials(custom, engine):
    trials = 0

    def boot(*args, data=b'', out=b'', code=0, image=BIN):
        nonlocal trials
        run([image / 'form-os', *engine, '--memory', '256', *args], data, out, code)
        trials += 1

    boot(data=b'\x00native\xff', out=b'\x00native\xff')
    boot('run', '4:keys', '2:first', 'upper', data=b'\x0b\x08\x0f\x0f\x12\x28\x04', out=b'HELLO\n')
    events = bytes(range(256))
    table = b'????abcdefghijklmnopqrstuvwxyz1234567890\n?\x08? ' + b'?' * 83
    boot('keys', data=events, out=table + table.upper())
    boot('first')
    boot('first', 'first', data=b'\nsecond\n', out=b'\n')
    for n in (65535, 65536, 65537):
        data = b'a' * n + b'\n' + b'\0b' * 70000
        boot('4:first', '3:upper', '2:relay', 'rot13', 'rot13', '1:mask',
             data=data, out=b'A' * n + b'\n')
    boot('first', data=b'a\0b', out=b'a\0b')
    boot('call', 'counter')
    boot('call', '3:counter', data=b'++?-7-!x\n', out=b'1221760?\n')
    boot('call', '4:counter', data=b'9' + b'?' * 65535 + b'+-!\n', out=b'9' * 65536 + b'090\n')
    boot('call', 'counter', data=b'?-+', out=b'090')
    boot('linux', '--', '/usr/bin/cat', data=b'ordinary', out=b'ordinary')
    boot('linux', '--elf', '/usr/bin/cat', '/usr/bin/cat', '--', '/bin/sh', '-ec',
         'cat | /bin/fip upper mask | cat', data=b'abc42\n', out=b'ABC##\n')
    boot('linux', '--', '/bin/sh', '-ec', '/bin/fip /usr/bin/cat', code=64)
    boot('title', data=b'abc\n', out=b'Abc\n', image=custom)
    boot('keypad', data=events, out=b'0123456789\n' + b'?' * 245, image=custom)
    boot('2:keypad', '4:redact', data=b'\x02\x03\n\x04', out=b'**\n*', image=custom)
    boot('redact', data=b'private\r\n\0\xff', out=b'*******\r\n**', image=custom)
    # This admitted service is intentionally dishonest. Truth is not required
    # by confinement. Empty response to data, silence, a bad edge and fuel
    # exhaustion are different from an allowed lie. All run in real guests.
    for data, out, code in ((b'normal', b'normal', 0), (b'Liar', b'Xiar', 0),
                            (b'E', b'', 1), (b'D', b'', 75), (b'F', b'', 1), (b'S', b'', 1)):
        boot('call', '4:fixture', data=data, out=out, code=code, image=custom)
    print(f'{engine or ["default"]}: {trials} Form OS guest boots passed', flush=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--tcg', action='store_true')
    p.add_argument('--kvm', action='store_true')
    args = p.parse_args()
    engines = [['--' + flag] for flag in ('kvm', 'tcg') if getattr(args, flag)]
    with tempfile.TemporaryDirectory() as path:
        custom = deploy(Path(path))
        routing(custom)
        print('Form OS publication, installation and routing checks passed', flush=True)
        for engine in engines or [[]]:
            boot_trials(custom, engine)


if __name__ == '__main__':
    main()
