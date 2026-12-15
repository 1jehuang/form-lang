#!/usr/bin/env python3
"""Compatibility entry for certified publication by the Form host."""
import argparse
import os
from pathlib import Path


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument('candidate', type=Path)
    parser.add_argument('output', type=Path)
    parser.add_argument('--profile', required=True)
    parser.add_argument('--certificate', required=True)
    args = parser.parse_args()
    # Preserve the caller's pathname interpretation. Only the host reads the
    # registry, captures the input, checks its proof and commits the output.
    candidate, output = args.candidate.absolute(), args.output.absolute()
    os.chdir(Path(__file__).resolve().parents[1])
    os.execv('./form', ['form', '--publish', candidate, output, '--profile', args.profile,
                       '--certificate', args.certificate])


if __name__ == '__main__':
    main()
