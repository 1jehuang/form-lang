"""Check one explicit paired ELF against the fixed formboot paging proof."""
import argparse
import hashlib
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
ENVELOPES = {
    101224: 'b1fcba68cfdd751a60507963c2a8854e5981a08273fe60e47bb7f96bb50b8db3',
    101096: '0c3b71e3bc38646c62928a5d7dee1076e1f2c625c6a1193e9b8c8fc510d9a2b9',
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('image', type=Path)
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
    return subprocess.run(['lake', 'env', 'lean', '--run', 'scripts/kpages/Check.lean'],
                          cwd=ROOT, input=image).returncode


if __name__ == '__main__':
    sys.exit(main())
