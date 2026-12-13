"""Check one explicit paired ELF against the fixed formboot paging proof."""
import argparse
import hashlib
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
ENVELOPES = {
    105836: 'f82117f67f2be9566a55389b5d01cc758367202531a3e2123dcab67256583af5',
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('image', type=Path)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--service-wire', action='store_true', help='require the full-gas ingress and sentinel profile')
    mode.add_argument('--wire', action='store_true', help='predict exact private UART transcript')
    mode.add_argument('--predict', action='store_true', help='validate job bounds and emit private expected receipts')
    args = parser.parse_args()
    with args.image.open('rb') as f:
        image = f.read(max(ENVELOPES) + 1)
    if len(image) not in ENVELOPES:
        sys.exit('FAIL: wrong paired ELF size')
    pinned = bytearray(image)
    for root in (0x4000, 0xe000):
        # Four table pages and 259 input words. Job CR3 is at job+8.
        pinned[root:root + 16384 + 2072] = bytes(16384 + 2072)
        pinned[root + 24584:root + 24592] = bytes(8)
    if hashlib.sha256(pinned).hexdigest() != ENVELOPES[len(image)]:
        sys.exit('FAIL: unrecognized ELF envelope')
    return subprocess.run([ROOT / '.lake/build/bin/formcheck'] +
                          (['--service-wire'] if args.service_wire else ['--wire'] if args.wire else
                           ['--predict'] if args.predict else []),
                          cwd=ROOT, input=image).returncode


if __name__ == '__main__':
    sys.exit(main())
