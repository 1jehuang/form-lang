#!/usr/bin/env python3
"""Admit exact bytes against a separately selected Lean policy, never execute them.

The administrator must pin the policy, trusted checkout, dependencies, build cache
and toolchain independently of the candidate. A candidate-selected policy can make
optimality vacuous. This is not a sandbox for unreviewed Lean modules/build hooks.
Stage the artifact immutably between this check and publication. The printed digest
identifies the checked snapshot, not whatever subsequently occupies the path.
"""
import argparse
import hashlib
import os
from pathlib import Path
import re
import stat
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
LIMIT = 1024 * 1024  # Fail closed before generating unbounded Lean syntax.
NAME = re.compile(r'[A-Za-z][A-Za-z0-9_]*(?:\.[A-Za-z][A-Za-z0-9_]*)+')


def qualified(value):
    if not NAME.fullmatch(value) or value.startswith('_root_.'):
        raise argparse.ArgumentTypeError('expected ASCII Module.declaration')
    return value


def snapshot(path):
    with os.fdopen(os.open(path, os.O_RDONLY | os.O_NONBLOCK), 'rb') as f:
        if not stat.S_ISREG(os.fstat(f.fileno()).st_mode):
            raise ValueError('expected a regular artifact file')
        data = f.read(LIMIT + 1)
        if len(data) > LIMIT:
            raise ValueError(f'artifact exceeds checker limit ({LIMIT} bytes)')
        return data


def check(root, path, policy, cert):
    data = snapshot(path)
    modules = list(dict.fromkeys(['FormLang.Runtime', policy.rsplit('.', 1)[0], cert.rsplit('.', 1)[0]]))
    subprocess.run(['lake', 'build', *('+' + m for m in modules)], cwd=root, check=True, timeout=180)
    imports = '\n'.join('import ' + m for m in modules)
    literal = ','.join(map(str, data))
    # The theorem is kernel checked. Also inspect its body to disallow inserted
    # arguments, coercions, typeclass synthesis or any proof other than cert.
    source = f'''import Lean
{imports}
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
theorem runtimeGateChecked : _root_.FormLang.Runtime.Certificate _root_.{policy} ([{literal}] : List UInt8) := @_root_.{cert}
open Lean in
run_meta do
  let info ← getConstInfo ``runtimeGateChecked
  unless (info.value? (allowOpaque := true)).any (fun e => e.consumeMData.isConstOf ``{cert}) do
    throwError "certificate is not exactly the named proof"
  for n in #[``runtimeGateChecked, ``{policy}, ``{cert}] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError m!"unapproved axiom in {{n}}: {{ax}}"
'''
    subprocess.run(['lake', 'env', 'lean', '-M2048', '-j1', '--stdin'], input=source,
                   text=True, cwd=root, check=True, timeout=180)
    return hashlib.sha256(data).hexdigest()


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('artifact', metavar='ELF_OR_BINARY', type=Path)
    p.add_argument('--policy', required=True, type=qualified, help='administrator-selected Module.policy')
    p.add_argument('--certificate', required=True, type=qualified, help='candidate Module.cert')
    args = p.parse_args()
    try:
        digest = check(ROOT, args.artifact, args.policy, args.certificate)
    except (ValueError, OSError, subprocess.SubprocessError) as e:
        sys.exit(f'release rejected: {e}')
    print(f'certified sha256={digest} policy={args.policy} proof={args.certificate}')


if __name__ == '__main__':
    main()
