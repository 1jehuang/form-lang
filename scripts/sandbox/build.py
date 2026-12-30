"""Stage the single-account release from a fresh, reviewed native kernel build.

Run from the trusted source tree. The result still needs independent approval.
The host is provisioned separately, never by this program.
"""
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import serve

# Native build inputs at 9c62213cc. Pin changes require requalification.
SOURCES = 'c1da0b683733a202db2f9800e25f6a11844871645449e249d79860c852296907'
COMPILER = 'd1e35f9bbc5892048eac05a1370fb5f6ef3923bf9e36a7ab6c71845a07d6e366'
PIN = {
    'jcode': 'c0aa9524978bc40c74b01b3899c710aa960719ded759ec938040cbad24b059d3',
    'form-tenant': '91797924e0369f1950171e9ac7bae626938c270e790af110b91a6bb0278658a5',
    'worker.py': '08ab4e3074874cff5df8faf6a5493fd32df3a16d38d4bfc1f7299dd73998c379',
}
ARTIFACTS = ('form-os', 'form-kernel', 'form-kernel.host.work', 'form-kernel.host.model',
             'form-kernel.elf', 'form-kernel.work', 'form-kernel.model', 'form-fip',
             'form-fip.work', 'form-fip.model', 'form-tenant')


def check(ok, reason):
    if not ok:
        raise ValueError(reason)


def sha(path):
    check(path.is_file() and not path.is_symlink(), 'expected regular release input')
    with path.open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()


def run(*cmd, cwd=None):
    return subprocess.check_output(cmd, text=True, cwd=cwd, timeout=90,
                                   env={'PATH': '/usr/bin:/bin', 'LC_ALL': 'C',
                                        'TMPDIR': os.environ.get('JCODE_SCRATCH_DIR', tempfile.gettempdir())})


def controller(kernel):
    fip = kernel / 'scripts/kernel/fip'
    check(sha(kernel / 'form') == COMPILER, 'unexpected Form compiler')
    with tempfile.TemporaryDirectory(dir=os.environ.get('JCODE_SCRATCH_DIR')) as scratch:
        proof, quote = (Path(scratch) / name for name in ('SandboxGate.form', 'sandbox.awk'))
        shutil.copyfile(fip / proof.name, proof)
        shutil.copyfile(fip / quote.name, quote)
        check(sha(proof) == '13b566b91accdfc32c3060c735cc467ceb3a16f3d4310e6f2ae6946a793ea6ad'
              and sha(quote) == '717f1a9dc6b9080a985485cc92c0292a3838b879f4ecae4ff482ec62715d5d54',
              'unexpected checkpoint contract')
        receipt = run(kernel / 'form', '--check', proof).splitlines()
        for name in ('sbStart', 'sbMatch', 'sbSeal', 'sbDeliver', 'sbDrop', 'sbExact'):
            check(receipt.count(f'checked {name} by term') == 1, 'missing proof: ' + name)
        gate = run('awk', '-f', quote, proof)
    template = (HERE / 'controller.py').read_text()
    marker = '# @CHECKPOINT_TABLE@\n'
    check(template.count(marker) == 1 and gate.count('\n') == 1 and gate.startswith('GATE = '),
          'bad gate extraction')
    source = template.replace(marker, gate)
    compile(source, 'form-sandbox', 'exec')
    return source


def stage(kernel, cli, monitor, dest):
    image = kernel / '.lake/serverless'
    check(run('bash', 'scripts/kernel/fip/form-os.sh', '--sources', cwd=kernel).strip() == SOURCES,
          'kernel sources not approved for this profile')
    before = run(image / 'form-os', 'check')
    check(before.endswith(f'Build inputs: {SOURCES} (checkout matched)\n'), 'not a fresh kernel build')
    files = {name: image / name for name in ARTIFACTS}
    files.update({name: HERE / 'host' / name for name in serve.POLICY})
    files.update({name: HERE / name for name in ('volume.py', 'checkpoint.py', 'serve.py')})
    files.update({'worker.py': monitor, 'jcode': cli, 'ssh-gate': HERE / 'host/ssh-gate'})
    for name, src in files.items():
        check(src.is_file() and not src.is_symlink(), 'missing or indirect input: ' + name)
        shutil.copyfile(src, dest / name)
    for name, pin in PIN.items():
        check(sha(dest / name) == pin, 'unapproved ' + name)
    (dest / 'form-sandbox').write_text(controller(kernel))
    for path in dest.iterdir():
        path.chmod(0o555 if path.name in serve.EXECUTABLE else 0o444)
    expected = before.replace('(checkout matched)', '(portable artifact; no checkout checked)')
    check(run(dest / 'form-os', 'check') == expected and run(image / 'form-os', 'check') == before,
          'kernel changed during publication')
    manifest = ''.join(f'{sha(p)}  {p.name}\n' for p in sorted(dest.iterdir()))
    sums = dest / 'SHA256SUMS'
    sums.write_text(manifest)
    sums.chmod(0o444)
    return sha(sums)


def publish(kernel, cli, monitor, out):
    check(not out.exists() and not out.is_symlink(), 'destination must be new')
    # A cross-parent rename changes '..' and requires write access to the
    # directory itself on Linux. Seal first, then rename within one parent.
    with tempfile.TemporaryDirectory(dir=out.parent, prefix='.release-') as tmp:
        target = Path(tmp)
        fingerprint = stage(kernel, cli, monitor, target)
        target.chmod(0o555)
        serve.inventory(target, fingerprint, os.geteuid())
        run('mv', '-nT', '--', target, out)
        check(not target.exists(), 'destination already exists')
    return fingerprint


if __name__ == '__main__':
    os.umask(0o077)
    if len(sys.argv) != 5:
        sys.exit('usage: build.py KERNEL_CHECKOUT PINNED_JCODE EXECUTION_WORKER.PY NEW_DIRECTORY')
    print('Form sandbox release SHA256:', publish(*(Path(x).absolute() for x in sys.argv[1:])))
