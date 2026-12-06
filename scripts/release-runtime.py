#!/usr/bin/env python3
"""Publish only a snapshot certified under an independently registered profile."""
import argparse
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
        subprocess.run([sys.executable, str(ROOT / 'scripts/check-runtime-release.py'),
                        str(staged), '--policy', registry[args.profile],
                        '--certificate', args.certificate], check=True)
        staged.chmod(0o755 if meta.st_mode & 0o111 else 0o644)
        os.replace(staged, args.output)
    print(f'published {args.output} under {args.profile}')


if __name__ == '__main__':
    try:
        main()
    except (OSError, subprocess.CalledProcessError, ValueError) as error:
        sys.exit(f'release refused: {error}')
