"""Run the native Form proof review as a Jcode job in a fresh dedicated VM.

The compiler and sources travel as workspace data over the ordinary worker
protocol. No host checkout is mounted and no worker-supplied log is a build
receipt. This is an internal workload, not an alternate admission path.
"""

import base64
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from test_bank_worker import contract
from test_solo_contract import ROOT, quote_sites, receipt, stage
from test_solo_worker import worker

ROOTS = ('SoloSelect', 'SoloOption', 'SoloPipe', 'SoloBootPolicy', 'SoloBoot', 'SoloJoin',
         'OctetPipe', 'OctetStoreCheck', 'OctetLinked')


def payload(src, launcher):
    stage(src)
    symbols = subprocess.check_output(['/usr/bin/nm', '-n', launcher.parent / 'form-kernel'])
    quote_sites(src, symbols)
    files = {}

    def visit(module):
        name = module + '.form'
        if name in files:
            return
        text = (src / name).read_text()
        files[name] = text
        for imported in re.findall(r'^import ([A-Za-z0-9_]+)$', text, re.M):
            visit(imported)

    for root in ROOTS:
        visit(root)
    return files


def review(w, sources):
    binary = (ROOT / 'form').read_bytes()
    digest = hashlib.sha256(binary).hexdigest()
    if (ROOT / 'bootstrap/form.sha256').read_text().strip() not in (digest, digest + '  form'):
        raise ValueError('unexpected compiler digest')
    manifest = [f'{digest}  form\n']
    # Keep every frame small. Each part except the last is a multiple of
    # three bytes, so only the final part needs base64 padding.
    size = 192 * 1024
    for start in range(0, len(binary), size):
        part = base64.b64encode(binary[start:start + size]).decode('ascii')
        w.call('write', file_path=f'part-{start // size:04}', content=part)
    for name, text in sources.items():
        w.call('write', file_path=name, content=text)
        manifest.append(f'{hashlib.sha256(text.encode()).hexdigest()}  {name}\n')
    w.call('write', file_path='inputs.sha256', content=''.join(manifest))
    result = w.call('bash', command='set -eo pipefail\ncat part-* | base64 -d > form\n'
                    'sha256sum --strict --check --status inputs.sha256\nchmod 700 form\n'
                    'rm part-*\nprintf verified')
    assert result.strip() == 'verified', result[:300]
    print(f'Guest verified the compiler and {len(sources)} pinned sources', flush=True)
    for module in ROOTS:
        expected = receipt(module)
        result = w.call('bash', command=f"./form --check {module}.form >check.log 2>&1 && "
                        f"grep -Fx '{expected}' check.log")
        assert result.strip() == expected, result[:300]
        print('PASS guest:', expected, flush=True)
    w.call('edit', file_path='IngressFlow.form', edits=[
        dict(old_string='(pipe op a b n buf give)', new_string='(tcp op a b n buf give)')])
    # Only type-check the altered declaration, never execute it.
    for root, theorem in (('SoloPipe', 'spRouted'), ('OctetPipe', 'ogRouted')):
        failure = f'declaration {theorem} failed type checking'
        result = w.call('bash', command=f'rc=0\n./form --check {root}.form >check.log 2>&1 || rc=$?\n'
                        f'test "$rc" = 1 && grep -F "{failure}" check.log')
        assert failure in result, result[:300]
        print('PASS guest: changing pipe to TCP rejected by', theorem)


def main(launcher, cli, suite):
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as scratch:
        top = Path(scratch).resolve()
        src, volume = top / 'src', top / 'volume'
        src.mkdir(mode=0o700)
        volume.mkdir(mode=0o700)
        sources = payload(src, launcher)
        with worker(top, launcher, cli, volume, suite) as (w, _):
            review(w, sources)


if __name__ == '__main__':
    if not __debug__ or len(sys.argv) != 4:
        raise SystemExit('usage: python3 -IBS run_solo_proofs.py FORM-OS JCODE WORKER_PROTOCOL.PY')
    main(Path(sys.argv[1]).resolve(strict=True), Path(sys.argv[2]).resolve(strict=True), contract(sys.argv[3]))
