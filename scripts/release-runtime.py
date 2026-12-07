#!/usr/bin/env python3
"""Publish only a snapshot certified under an independently registered profile."""
import argparse
import hashlib
import zipfile
import json
import os
from pathlib import Path
import stat
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('candidate', type=Path)
    p.add_argument('output', type=Path)
    p.add_argument('--profile', required=True, help='reviewed task/target/objective key')
    p.add_argument('--certificate', required=True, help='qualified Lean theorem about the final bytes')
    args = p.parse_args()
    registry = json.loads((ROOT / 'config/runtime-policies.json').read_text())
    if args.profile not in registry:
        p.error(f'no approved timing policy for {args.profile!r}; no artifact published')
    # Copy once into a private staging directory on the destination filesystem.
    # Do not verify one pathname and later publish bytes re-read from the input.
    with tempfile.TemporaryDirectory(dir=args.output.parent) as d:
        staged = Path(d) / 'candidate.bin'
        with os.fdopen(os.open(args.candidate, os.O_RDONLY | os.O_NONBLOCK), 'rb') as src:
            meta = os.fstat(src.fileno())
            if not stat.S_ISREG(meta.st_mode):
                raise ValueError('candidate must be a regular file')
            data = src.read(1024 * 1024 + 1)
            if len(data) > 1024 * 1024:
                raise ValueError('candidate exceeds the 1 MiB checker limit')
            staged.write_bytes(data)
        policy = registry[args.profile]
        subprocess.run([sys.executable, str(ROOT / 'scripts/check-runtime-release.py'),
                        str(staged), '--policy', policy['policy'],
                        '--certificate', args.certificate], check=True)
        rev = subprocess.check_output(['git','rev-parse','HEAD'], cwd=ROOT, text=True).strip()
        sources = {}
        modules = {d.rsplit('.', 1)[0] for d in (args.certificate, policy['policy'])}
        modules.update(('FormLang.Runtime', 'FormLang.RuntimeMemory'))
        for module in sorted(modules):
            name = module.replace('.', '/') + '.lean'
            sources[name] = (ROOT/name).read_bytes()
            pinned = subprocess.check_output(['git','show',f'{rev}:{name}'], cwd=ROOT)
            if pinned != sources[name]:
                raise ValueError(f'commit the verified module before publishing: {name}')
        imports = list(dict.fromkeys(d.rsplit('.',1)[0] for d in (policy['policy'], args.certificate)))
        witness = ''.join(f'import {m}\n' for m in imports) + (
            'set_option maxRecDepth 32768\nset_option maxHeartbeats 8000000\n'
            f'example : FormLang.Runtime.Released {policy["policy"]} '
            f'({list(data)} : List UInt8) := @{args.certificate}\n')
        manifest = dict(format='formlang-certified-v1', profile=args.profile, contract=policy,
                        certificate=args.certificate, git_revision=rev,
                        toolchain=(ROOT/'lean-toolchain').read_text().strip(),
                        sha256=hashlib.sha256(data).hexdigest(),
                        trusted_axiom_allowlist=['propext','Classical.choice','Quot.sound'],
                        replay='Use the trusted pinned checkout and toolchain. Run scripts/check-runtime-release.py on artifact.bin with --policy contract.policy and --certificate certificate from this manifest.')
        bundle = Path(d)/'release.zip'
        with zipfile.ZipFile(bundle,'x',compression=zipfile.ZIP_DEFLATED) as z:
            z.write(staged,'artifact.bin')
            z.writestr('manifest.json',json.dumps(manifest,indent=2)+'\n')
            z.writestr('Witness.lean',witness)
            for name, contents in sources.items(): z.writestr('sources/'+name,contents)
        os.replace(bundle,args.output)
    print(f'published {args.output} under {args.profile}')


if __name__ == '__main__':
    try:
        main()
    except (OSError, subprocess.CalledProcessError, ValueError) as error:
        sys.exit(f'release refused: {error}')
