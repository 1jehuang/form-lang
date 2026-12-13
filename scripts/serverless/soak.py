"""Local paired QEMU regression. Run python3 scripts/serverless/soak.py --seed 17.

Requires a built .lake/serverless/paired.elf. Serial boots inherit paired.boot's
30s checker and 10s VM deadlines, process limits and bounded serial capture.
Successful completion depends on supervisor retirement and zero scans, not
an independent inspection of RAM. Each boot is fresh, not long-lived reuse.
"""
import argparse
from collections import Counter
from contextlib import redirect_stdout
import hashlib
import io
import json
from math import ceil
from pathlib import Path
import random
import subprocess
import sys
import tempfile
import time
from unittest.mock import patch

import ingress
from paired import ROOT, boot


PROBE = (255, b'\x01\x00\x01', 3)


def cases(seed):
    """One 20-boot block covers every peer class in both positions."""
    rng = random.Random(seed)
    while True:
        arg = rng.randrange(256)
        full = bytes(rng.randrange(3) for _ in range(256))
        peers = [
            ('empty', (arg, b'', 0)),
            ('wrap-up', (255, b'\x01', 1)),
            ('wrap-down', (0, b'\x02', 1)),
            ('noop', (arg, bytes(256), 256)),
            ('full', (arg, full, 256)),
            ('short-gas', (arg, full, 255)),
            ('zero-gas', (arg, b'\x01', 0)),
            ('invalid-first', (arg, b'\x03', 1)),
            ('invalid-last', (arg, full[:-1] + b'\xff', 256)),
            ('spare-gas', (arg, full[:rng.randrange(1, 256)], 256)),
        ]
        rng.shuffle(peers)
        for label, peer in peers:
            yield label, (PROBE, peer)
            yield label, (peer, PROBE)


def expected(arg, code, gas):
    # Guest faults, invalid opcodes and insufficient gas share one wire result.
    if len(code) > gas or any(op > 2 for op in code):
        return None
    return (arg + code.count(1) - code.count(2)) % 256


def validate(pair, got):
    want = [expected(*job) for job in pair]
    if got != want or any(v is not None and type(v) is not int for v in got):
        raise RuntimeError(f'expected {want}, received {got!r}')


def host_controls(directory, blob):
    """Force a checker error before QEMU. Never count it as a guest rejection."""
    bad = directory / 'corrupt.elf'
    bad.write_bytes(bytes([blob[0] ^ 1]) + blob[1:])
    account = directory / 'lane'
    ingress.init(account, 1)
    call = {'epoch': 0, 'input': 42, 'program': '01'}
    # Failed execution must consume epoch and fuel. A quota denial must not
    # consume the next epoch, which remains usable for a free cancellation.
    requests = [call, {'epoch': 0, 'cancel': True},
                dict(call, epoch=1), {'epoch': 1, 'cancel': True}]
    stream = io.BytesIO(b''.join(json.dumps(r).encode() + b'\n' for r in requests))
    output = io.StringIO()
    with patch.object(ingress, 'IMAGE', bad), redirect_stdout(output):
        ingress.serve(account, stream)
    replies = [json.loads(line) for line in output.getvalue().splitlines()]
    statuses = ['execution_error', 'rejected', 'rejected', 'cancelled']
    if replies != [{'status': s} for s in statuses]:
        raise RuntimeError(f'host error/replay/quota control failed: {replies!r}')
    return statuses


def run(args, directory):
    # Hold a single bounded snapshot even if another build replaces the image.
    with args.image.open('rb') as source:
        blob = source.read(105837)
    if len(blob) != 105836:
        raise RuntimeError('wrong paired image size')
    image = directory / 'paired.elf'
    image.write_bytes(blob)
    digest = hashlib.sha256(blob).hexdigest()
    print(f'seed={args.seed} boots={args.boots} image_sha256={digest}', flush=True)
    controls = host_controls(directory, blob)
    schedule = cases(args.seed)
    coverage = Counter()
    timings = []
    rejected = 0
    start = time.perf_counter()
    for index in range(1, args.boots + 1):
        label, pair = next(schedule)
        try:
            before = time.perf_counter()
            got = boot(image, *pair)
            timings.append(time.perf_counter() - before)
            validate(pair, got)
        except (OSError, ValueError, RuntimeError, subprocess.SubprocessError) as exc:
            raise RuntimeError(f'seed={args.seed} boot={index} peer={label} '
                               f'probe_slot={(index-1)%2}: {exc}') from exc
        coverage[label] += 1
        rejected += got.count(None)
    elapsed = time.perf_counter() - start
    timings.sort()
    print(json.dumps({
        'status': 'PASS', 'seed': args.seed, 'image_sha256': digest,
        'boots': args.boots, 'invocations': 2 * args.boots,
        'expected_guest_failures': rejected, 'peer_cases': coverage,
        'host_error_replay_quota_cancel': controls,
        'reset': 'indirect via boot completion only',
        'wall_seconds': round(elapsed, 4),
        'boots_per_second': round(args.boots / elapsed, 3),
        'invocations_per_second': round(2 * args.boots / elapsed, 3),
        'paired_boot_ms': {f'p{p}': round(1000 * timings[ceil(p * args.boots / 100) - 1], 2)
                           for p in (50, 95, 100)},
        'scope': 'serial checker + QEMU, excluding host controls, no timing or isolation guarantees',
    }, sort_keys=True))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--boots', type=int, default=20, help='20..200 serial boots')
    parser.add_argument('--seed', type=int, default=17)
    parser.add_argument('--image', type=Path, default=ROOT / '.lake/serverless/paired.elf')
    args = parser.parse_args()
    if not 20 <= args.boots <= 200 or not 0 <= args.seed < 2**64:
        parser.error('require 20..200 boots and an unsigned 64-bit seed')
    try:
        with tempfile.TemporaryDirectory(dir=ROOT) as tmp:
            run(args, Path(tmp))
    except (OSError, RuntimeError, ValueError, subprocess.SubprocessError) as exc:
        sys.exit(f'FAIL: {exc}')


if __name__ == '__main__':
    main()
