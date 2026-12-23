#!/usr/bin/env python3
"""Legacy diagnostic only. Use Form --publish with a registered spec to certify a release."""
import argparse
import os
from pathlib import Path


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument('artifact', type=Path)
    parser.add_argument('--policy', required=True)
    parser.add_argument('--certificate', required=True)
    args = parser.parse_args()
    # The host opens its trusted modules in the checkout. Keep the caller's
    # path interpretation even if the original invocation was elsewhere.
    artifact = args.artifact.absolute()
    os.chdir(Path(__file__).resolve().parents[1])
    os.execv('./form', ['form', '--check-runtime', artifact, '--policy', args.policy,
                       '--certificate', args.certificate])


if __name__ == '__main__':
    main()
