"""Linux x86 sysfs/proc allowlist plus an own-thread hardware counter probe."""
import errno
import json
import os
import platform
import subprocess
import tempfile
from pathlib import Path

ROOT = Path('/sys/devices/system/cpu')


def read(path):
    try:
        return path.read_text().strip()
    except (FileNotFoundError, PermissionError):
        return None


def fields(directory, names):
    return {name: read(directory / name) for name in names.split()}


def cpus(spec):
    out = set()
    for part in spec.split(','):
        ends = list(map(int, part.split('-')))
        out.update(range(ends[0], ends[-1] + 1))
    return out


def collect(probe):
    inventory = fields(ROOT, 'present online offline possible')
    inventory.update(kernel=platform.release(), architecture=platform.machine(),
                     affinity=sorted(os.sched_getaffinity(0)),
                     perf_event_paranoid=read(Path('/proc/sys/kernel/perf_event_paranoid')),
                     intel_pstate=fields(ROOT / 'intel_pstate', 'status no_turbo min_perf_pct max_perf_pct'))
    cpuinfo = {}
    for block in Path('/proc/cpuinfo').read_text().strip().split('\n\n'):
        values = dict(tuple(s.strip() for s in line.split(':', 1)) for line in block.splitlines() if ':' in line)
        cpuinfo[int(values['processor'])] = {k: values.get(k) for k in ('vendor_id', 'model name', 'cpu family', 'model', 'stepping', 'microcode')}
    pmus = inventory['pmus'] = {}
    for name in ('cpu_core', 'cpu_atom'):
        path = Path('/sys/bus/event_source/devices') / name
        if path.exists():
            pmus[name] = fields(path, 'type cpus events/cpu-cycles')
    inventory['policies'] = {p.name: fields(p, 'affected_cpus related_cpus base_frequency cpuinfo_min_freq cpuinfo_max_freq scaling_min_freq scaling_max_freq scaling_driver scaling_governor energy_performance_preference') for p in sorted((ROOT / 'cpufreq').glob('policy*'))}
    rows = inventory['cpus'] = []
    for cpu in sorted(cpus(inventory['present'])):
        path = ROOT / f'cpu{cpu}'
        pmu = next((n for n, v in pmus.items() if cpu in cpus(v['cpus'])), None)
        row = dict(cpu=cpu, identity=cpuinfo.get(cpu), pmu=pmu,
                   topology=fields(path / 'topology', 'physical_package_id die_id cluster_id core_id thread_siblings_list'),
                   policy=(path / 'cpufreq').resolve().name if (path / 'cpufreq').exists() else None,
                   cache=[fields(p, 'id level type size coherency_line_size ways_of_associativity number_of_sets shared_cpu_list') for p in sorted((path / 'cache').glob('index*'))])
        if cpu not in inventory['affinity']:
            result = {'status': 'outside_affinity'}
        elif pmus and pmu is None:
            result = {'status': 'unknown_pmu'}
        else:
            result = json.loads(subprocess.check_output([probe, str(cpu), pmus[pmu]['type'] if pmu else '0']))
            if 'errno' in result:
                result['errno_name'] = errno.errorcode.get(result['errno'])
        row['cycle_probe'] = result
        rows.append(row)
    return inventory


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as tmp:
        probe = Path(tmp) / 'cycles'
        subprocess.run(['cc', '-std=c11', '-Wall', '-Wextra', '-Werror', '-O2', Path(__file__).with_name('cycles.c'), '-o', probe], check=True)
        print(json.dumps(collect(probe), indent=2))
