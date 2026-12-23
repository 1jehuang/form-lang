#!/usr/bin/env python3
"""Paired SERVICE development evidence. Never authorizes hardware use."""

import argparse
import hashlib
import json
from pathlib import Path
import platform
from statistics import median
import struct
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
PROFILE = 'scripts/serverless/isolation.py'
BOOT = 'scripts/formboot/boot.S'
CONSOLE = 'scripts/formboot/console.inc'
LIFECYCLE = 'scripts/serverless/lifecycle.inc'
ISOLATION = 'FormLang/Architecture/ServiceIsolation.lean'
POLICIES = 'config/runtime-policies.json'
TARGET = 'config/service-platform-v1.json'
BASELINE = 'scripts/service-platform/xps388h-v1-samples.json'
IMAGE = '.lake/serverless/paired.elf'
BODIES = ('invoke256', 'reset1024')

# Bind each observation to the complete source, not a token in a comment.
SNAPSHOT = {
    PROFILE: '81065fb4370502628a58fabd26a0691282ab013526b634cefe837a8f7b60caec',
    BOOT: 'f57280a0ab20c7cd34c4ba333552bc8a60b4e2b09e373f2e923f3e0b7e04b186',
    CONSOLE: 'c1c87743349f03bc6b8e83fd8a832a6e28b210f1d22cd1e4ba4424437d9ae967',
    LIFECYCLE: '8d1bd570b1ec7cba04c354004e8fea234f3387aa955aefc557bb489d38c7f95f',
    ISOLATION: 'd614035034ed5bacf872ff8f4f7d437e16830d5117022b60dd11b86171814096',
    POLICIES: '4e9846b4b7d977d6c97a09a6853c6be59887232bb789547488454e7fbade87b7',
    TARGET: 'f5ffbb2b2841bcff72044f8b2d417c3ae65aa1ed5c5b4d640f94c7c6c3dd126d',
    BASELINE: 'fd35af107ec0bcb72ead45bd76aeaee752f8f928908a7d9859d2685c354b37c5',
    'scripts/service-platform/sample.py': '0a2fad82ea3712dcd9227401a49920c209d41567b963e84206046d8239489d8c',
    'scripts/kernel/objects.py': '8c02ccb4e3bbe1aceafac709cca01501999504db243df75ab506fb5b6f2f2ad2',
    'scripts/kernel_artifacts.py': '4aa96d5a1bc7be7f0569c54d8d127272fcdf8f9c33bf6713b2b7d11ea1d60787',
    'scripts/form_objects.py': 'ac188dc023ab3107b5af45466896bf598ff967f39f9c68c161b2a7f9ffae448a',
    'FormLang/KernelReset.form': '621716eeb96e5e691b8e4562f758bc1040cfbb3353bd2ddc374e2f9561276c4f',
    'FormLang/KernelInvoke.form': '951525473a585972c0ce7391ed0afde8c8a3da2c3c672eb6f9eb3ba322d390fc',
    'scripts/service-platform/sample.c': 'b60462d471fc079d474cfc043916cb6accad642e5d2066808e34f5e8572422a4',
    'scripts/service-platform/guest.py': 'd8f7bcf8bb2210e6149fd88b5627ad52aff9429eba4fa9f6b6830c47525d356f',
    'scripts/serverless/emit.lean': '66559044c0d0575f5ee6790d88f77d06b2db94803d227742f90368a1856a9e11',
    'scripts/check-xps388h.py': '54b0b4efd891dea026686add526520b9b4a73c032db898e4b2d22c2095c2a097',
    'FormLang/Hardware/Xps388H.lean': 'ddc990f2cb635573aec9b9773d4a80db8ba1626f7d3071d8715cc900ed445626',
    'scripts/kpages/check.py': '569e1b8c60541cc2ab4f4ca67b0a6064c888ca3e710b5294c66476cfd0286ce9',
    'scripts/serverless/anchor.py': 'c2c0964f9747beef0eb5a85ef13241851ba5572f108004e3c3d22aa42255fde1',
    'scripts/serverless/ingress.py': 'b8d690ee7d397b1cd2f95b5acd1952ac495d153037514d55f2e0fbdebff5af43',
    'scripts/serverless/paired.py': '55a5fdd35722e0df946bb3f823f969347db3490311c18a18066309be87ed18ad',
    'scripts/serverless/guard.py': '0d2b9a6dc9bd46f420ad0f4ba4d524d37b00aff457f94e478898660d4184dd5d',
    'scripts/serverless/inventory.py': 'b429702f4d4f11b5907de83c9f41c32af7e3ac640c58479fffe433596c6982c2',
    'scripts/serverless/kvm_accept.py': '6c5982d2ae425618f410c6c46be337f100abb6d62cc15b6e04c9a850537b20fe',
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
    'review': (POLICIES, 'No physical SERVICE target or complete service artifact is registered.',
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


def test_snapshot():
    expected = {'one_cpu', 'boot_trust', 'dma', 'interrupts', 'device_ownership',
                'resets', 'timing_speculation', 'review'}

    def check(result, bad=None):
        if result['ready'] is not False or set(result['blockers']) != expected:
            raise AssertionError('expected refusal with all eight blockers')
        mismatched = [k for k, v in result['sources'].items() if not v['matches_snapshot']]
        if mismatched != ([] if bad is None else [bad]):
            raise AssertionError('snapshot mismatch')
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


def batch_medians(runs):
    """Three independent processes, not a pool of 153 correlated batches."""
    if type(runs) is not list or len(runs) != 3:
        raise ValueError('expected three sample runs')
    medians = {body: [] for body in BODIES}
    for run in runs:
        if (type(run) is not dict or set(run) != {'cpu', 'iterations', *BODIES}
                or type(run['cpu']) is not int or run['cpu'] != 0
                or type(run['iterations']) is not int or run['iterations'] != 4096):
            raise ValueError('wrong benchmark schema, CPU or iteration count')
        for body in BODIES:
            samples = run[body]
            if (type(samples) is not list or len(samples) != 51 or
                    not all(type(x) is int and x > 0 for x in samples)):
                raise ValueError(f'invalid {body} batch times')
            medians[body].append(median(samples))
    return medians


def compare(policy, runs):
    result = {}
    for body, values in batch_medians(runs).items():
        base = policy['baseline_batch_ns'][body]
        limit = base * (100 + policy['maximum_regression_percent']) // 100
        result[body] = {'run_medians_ns': values, 'median_ns': median(values),
                        'baseline_ns': base, 'limit_ns': limit, 'passed': median(values) <= limit}
    return result


def load_target(snapshot):
    changed = [k for k, v in snapshot['sources'].items() if not v['matches_snapshot']]
    if changed:
        raise ValueError('unreviewed source or reference: ' + ', '.join(changed))
    target = json.loads((ROOT / TARGET).read_bytes())
    raw = batch_medians(json.loads((ROOT / BASELINE).read_bytes()))
    if {k: median(v) for k, v in raw.items()} != target['performance']['baseline_batch_ns']:
        raise ValueError('reference medians disagree with raw samples')
    return target


def read_host(reference):
    """Linux reports, not attestation. Never collect serial numbers or UUIDs."""
    cpu = Path('/sys/devices/system/cpu')
    blocks = Path('/proc/cpuinfo').read_text().strip().split('\n\n')
    cpus = []
    for block in blocks:
        fields = dict((k.strip(), v.strip()) for k, v in
                      (line.split(':', 1) for line in block.splitlines() if ':' in line))
        flags = set(fields['flags'].split())
        cpus.append({'id': int(fields['processor']), 'hypervisor': 'hypervisor' in flags,
                     'missing': sorted(set(reference['required_flags']) - flags),
                     'model': {k: fields[k] for k in reference['processor']}})

    def attributes(path, keys):
        return {k: (path / k).read_text().strip() for k in keys}

    efi = {}
    for var in reference['efi']:
        path = Path('/sys/firmware/efi/efivars') / (var + '-8be4df61-93ca-11d2-aa0d-00e098032b8c')
        data = path.read_bytes()
        if len(data) != 5:
            raise ValueError(f'unexpected {var} layout')
        efi[var] = data[4]
    # Stable addresses and group members, not ephemeral IOMMU group numbers.
    rows = []
    for dev in sorted(Path('/sys/bus/pci/devices').iterdir()):
        identity = attributes(dev, ('class', 'vendor', 'device', 'revision'))
        group = sorted(q.name for q in (dev / 'iommu_group/devices').iterdir())
        rows.append([dev.name, *identity.values(), group])
    pci = hashlib.sha256(json.dumps(rows, separators=(',', ':')).encode()).hexdigest()

    def version(tool):
        return subprocess.check_output([tool, '--version'], text=True, timeout=10).splitlines()[0]

    return {'dmi': attributes(Path('/sys/class/dmi/id'), reference['dmi']),
            'online': (cpu / 'online').read_text().strip(),
            'cpus': sorted(cpus, key=lambda c: c['id']),
            'cpu0': attributes(cpu / 'cpu0/cpufreq', reference['cpu0']), 'efi': efi,
            'iommu_units': len(list(Path('/sys/class/iommu').iterdir())),
            'pci_devices': len(rows), 'pci_groups': len({tuple(row[-1]) for row in rows}),
            'pci_sha256': pci, 'system': [platform.system(), platform.machine(), platform.release()],
            'cc': version('cc'), 'qemu': version('qemu-system-x86_64')}


def drift(reference, observed):
    expected = {k: v for k, v in reference.items() if k not in ('processor', 'required_flags')}
    expected['cpus'] = [{'id': i, 'hypervisor': False, 'missing': [], 'model': reference['processor']}
                        for i in range(16)]
    changes = {}

    def compare_field(path, want, got):
        if type(want) is dict and type(got) is dict:
            for key in sorted(want.keys() | got.keys()):
                field = path + '.' + key if path else key
                if key not in want or key not in got:
                    changes[field] = {'expected': want.get(key), 'observed': got.get(key)}
                else:
                    compare_field(field, want[key], got[key])
        elif type(want) is list and type(got) is list and len(want) == len(got):
            for index, (left, right) in enumerate(zip(want, got)):
                compare_field(f'{path}[{index}]', left, right)
        elif type(want) is not type(got) or want != got:
            changes[path] = {'expected': want, 'observed': got}

    compare_field('', expected, observed)
    return changes


def require_match(inventory, phase):
    if inventory['mismatches']:
        detail = json.dumps(inventory['mismatches'], sort_keys=True)
        raise ValueError(f'{phase}: host differs from reference: {detail}')


def image_digests(image):
    # Same two 259-word slots as the Lean staged witness. Check them again in
    # the actual sealed descriptor, not just this independently staged buffer.
    if len(image) != 105836:
        raise ValueError('wrong template size')
    staged = bytearray(image)
    for offset, arg, op in ((0x8000, 41, 1), (0x12000, 0, 2)):
        struct.pack_into('<4Q2040x', staged, offset, arg, 1, 1, op)
    return {'template_sha256': hashlib.sha256(image).hexdigest(),
            'staged_sha256': hashlib.sha256(staged).hexdigest()}


def inventory(target):
    if source_digest(IMAGE) != target['template_sha256']:
        raise ValueError('unrecognized SERVICE template')
    images = image_digests((ROOT / IMAGE).read_bytes())
    if any(target[k] != v for k, v in images.items()):
        raise ValueError('image drift')
    observed = read_host(target['reference'])
    return {'target': target['id'], **images, 'observed': observed,
            'mismatches': drift(target['reference'], observed)}


def exercise(result, target):
    def run(*cmd):
        subprocess.run(cmd, cwd=ROOT, stdout=sys.stderr, check=True, timeout=1800)

    def capture(script):
        return json.loads(subprocess.check_output(
            [sys.executable, '-B', 'scripts/service-platform/' + script], cwd=ROOT, timeout=150))

    run('scripts/check-service-proofs.sh', IMAGE)
    run('lake', 'build', 'formcheck')
    run(sys.executable, '-B', 'scripts/check-xps388h.py')
    result['formcheck_sha256'] = source_digest('.lake/build/bin/formcheck')
    result['guests'] = capture('guest.py')
    # No retries, selection of fastest runs, or automatic baseline updates.
    result['samples'] = [capture('sample.py') for _ in range(3)]
    result['performance'] = compare(target['performance'], result['samples'])
    if load_target(report()) != target or source_digest('.lake/build/bin/formcheck') != result['formcheck_sha256']:
        raise ValueError('reference or formcheck changed during exercise')
    after = inventory(target)
    if after != result['inventory']:
        result['inventory_after'] = after
        require_match(after, 'postflight')
        raise ValueError('inventory changed during exercise')
    if not all(row['passed'] for row in result['performance'].values()):
        raise ValueError('native median regression')


def self_test():
    test_snapshot()
    target = load_target(report())
    reference = target['reference']
    fixture = {k: v for k, v in reference.items() if k not in ('processor', 'required_flags')}
    cpus = [{'id': n, 'model': reference['processor'], 'missing': [], 'hypervisor': False}
            for n in range(16)]
    fixture['cpus'] = cpus
    if drift(reference, fixture):
        raise AssertionError('rejected reference inventory')
    for k in fixture:
        if list(drift(reference, {**fixture, k: None})) != [k]:
            raise AssertionError(f'accepted drift in {k}')
    for field, change in [('id', {'id': 0}), ('missing', {'missing': ['nx']}),
                          ('hypervisor', {'hypervisor': True}),
                          ('model.microcode', {'model': {**reference['processor'], 'microcode': 'unknown'}})]:
        altered = {**fixture, 'cpus': cpus[:-1] + [{**cpus[-1], **change}]}
        if list(drift(reference, altered)) != ['cpus[15].' + field]:
            raise AssertionError('misidentified a mismatched secondary CPU')
    setting = 'energy_performance_preference'
    altered = {**fixture, 'cpu0': {**fixture['cpu0'], setting: 'performance'}}
    changes = drift(reference, altered)
    if changes != {'cpu0.' + setting: {'expected': 'balance_power', 'observed': 'performance'}}:
        raise AssertionError('incorrect CPU 0 power drift diagnosis')
    for phase in ('preflight', 'postflight'):
        try:
            require_match({'mismatches': changes}, phase)
        except ValueError as e:
            if phase in str(e) and 'cpu0.' + setting in str(e):
                continue
        raise AssertionError('accepted a changed power profile')
    policy = target['performance']
    runs = json.loads((ROOT / BASELINE).read_bytes())
    checks = compare(policy, runs)
    for body, row in checks.items():
        for over in (0, 1):
            measured = compare(policy, [{**r, body: [row['limit_ns'] + over] * 51} for r in runs])
            if [k for k in measured if not measured[k]['passed']] != ([body] if over else []):
                raise AssertionError('incorrect regression threshold')
    for bad in (runs[:-1], runs + runs[:1], *([*runs[:2], {**runs[2], **change}] for change in (
            {'cpu': False}, {'cpu': 1}, {'iterations': 4095}, {'extra': True},
            {'invoke256': [True] * 51}, {'reset1024': [0] * 51}, {'reset1024': [1] * 50}))):
        try:
            batch_medians(bad)
        except ValueError:
            continue
        raise AssertionError('accepted malformed measurements')
    print('PASS: snapshot, inventory drift, reference medians and refusal controls. Platform remains blocked.')


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--self-test', action='store_true', help='offline refusal and regression controls')
    mode.add_argument('--inventory', action='store_true', help='compare host reports and image digests')
    mode.add_argument('--exercise', action='store_true', help='run proofs, both guests and native comparisons')
    args = parser.parse_args()
    if args.self_test:
        self_test()
        return 0
    result = report()
    if args.inventory or args.exercise:
        result['evidence_passed'] = False
        try:
            target = load_target(result)
            result['inventory'] = inventory(target)
            require_match(result['inventory'], 'preflight')
            if args.exercise:
                exercise(result, target)
            result['evidence_passed'] = True
        except (OSError, ValueError, KeyError, IndexError, subprocess.SubprocessError) as e:
            result['error'] = str(e)
    print(json.dumps(result, indent=2, sort_keys=True))
    # A successful development check is not a successful deployment check.
    return 0 if result.get('evidence_passed') else 1


if __name__ == '__main__':
    raise SystemExit(main())
