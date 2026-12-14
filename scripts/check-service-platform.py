#!/usr/bin/env python3
"""Offline paired SERVICE source inventory. Never authorizes hardware use."""

import argparse
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PROFILE = 'scripts/serverless/isolation.py'
BOOT = 'scripts/formboot/boot.S'
CONSOLE = 'scripts/formboot/console.inc'
LIFECYCLE = 'scripts/serverless/lifecycle.inc'
ISOLATION = 'FormLang/Architecture/ServiceIsolation.lean'
POLICIES = 'config/runtime-policies.json'

# Bind each observation to the complete source, not a token in a comment.
SNAPSHOT = {
    PROFILE: '81065fb4370502628a58fabd26a0691282ab013526b634cefe837a8f7b60caec',
    BOOT: 'f57280a0ab20c7cd34c4ba333552bc8a60b4e2b09e373f2e923f3e0b7e04b186',
    CONSOLE: 'c1c87743349f03bc6b8e83fd8a832a6e28b210f1d22cd1e4ba4424437d9ae967',
    LIFECYCLE: '8d1bd570b1ec7cba04c354004e8fea234f3387aa955aefc557bb489d38c7f95f',
    ISOLATION: 'd614035034ed5bacf872ff8f4f7d437e16830d5117022b60dd11b86171814096',
    POLICIES: '374f1948f28166aa627d1f6c5b1f869df6816889b8748d4265498171c3965827',
}

# (source, observed fact, outstanding physical precondition)
GAPS = {
    'one_cpu': (PROFILE, 'command requests -smp 1 under TCG.',
                'One active logical CPU throughout, all other cores and siblings quiescent.'),
    'boot_trust': (BOOT, '_start assumes Multiboot v1, flat protected mode and paging off.',
                   'Authenticated firmware, loader and image, correct RAM map and entry state.'),
    'dma': (PROFILE, 'microvm requests fw_cfg_io.dma_enabled=off and no NIC.',
            'All DMA masters absent or confined away from protected memory from boot through reset.'),
    'interrupts': (BOOT, 'PIT and PIC setup selects IRQ0 and installs timer_gate.',
                   'Bounded timer delivery and validated routing, nesting, faults, NMI and SMI behavior.'),
    'device_ownership': (CONSOLE, 'Console completion writes port 0xf4 then halts.',
                         'Exclusive device control, authenticated channels and a real completion protocol.'),
    'resets': (LIFECYCLE, 'Single-use slot epochs and calls to form_reset.',
               'Crash and power reset recovery with scrubbing, durable epochs and rollback protection.'),
    'timing_speculation': (ISOLATION, 'count_discloses relates guest work to the bitset result.',
                           'Reviewed observer model covering timing, caches, contention and speculative leakage.'),
    'review': (POLICIES, 'Only demo-copy/toy-v6/exact-scope is registered.',
               'Independent review of a versioned physical target, artifact, assumptions and evidence.'),
}


def source_digest(name):
    path = ROOT
    for part in Path(name).parts:
        path /= part
        if path.is_symlink():
            raise OSError('not a repository source')
    if not path.is_file():
        raise OSError('expected a regular file')
    return hashlib.sha256(path.read_bytes()).hexdigest()


def report(digest=source_digest):
    sources = {}
    for name, expected in SNAPSHOT.items():
        try:
            actual = digest(name)
        except OSError:
            actual = None
        sources[name] = {'sha256': actual, 'matches_snapshot': actual == expected}
    blockers = {}
    for key, (name, observation, required) in GAPS.items():
        blockers[key] = {
            'source': name,
            'observed': observation if sources[name]['matches_snapshot'] else None,
            'unmet': required,
        }
    return {'ready': False, 'sources': sources, 'blockers': blockers}


def self_test():
    expected = {'one_cpu', 'boot_trust', 'dma', 'interrupts', 'device_ownership',
                'resets', 'timing_speculation', 'review'}

    def check(result, bad=None):
        if result['ready'] is not False or set(result['blockers']) != expected:
            raise AssertionError('expected refusal with all eight blockers')
        for row in result['blockers'].values():
            if not row['unmet'] or bool(row['observed']) != (row['source'] != bad):
                raise AssertionError(row)

    check(report())
    for target in SNAPSHOT:
        def missing(name):
            if name == target:
                raise FileNotFoundError(name)
            return SNAPSHOT[name]

        check(report(missing), target)
        changed = dict(SNAPSHOT)
        changed[target] = hashlib.sha256(b'{"approved":true}').hexdigest()
        check(report(changed.__getitem__), target)
    print('PASS: snapshot and refusal controls. Platform remains blocked.')


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument('--self-test', action='store_true', help='test refusal, not readiness')
    if parser.parse_args().self_test:
        self_test()
        return 0
    print(json.dumps(report(), indent=2, sort_keys=True))
    return 1


if __name__ == '__main__':
    raise SystemExit(main())
