"""Render a new full-session Form record once, without modifying old races."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
from collections import defaultdict
from statistics import median

from leaderboard import LOG, report


def record_run(rows, run):
    sessions = defaultdict(list)
    for row in rows:
        sessions[row['run']].append(row)
    if run not in sessions:
        raise ValueError('unknown session')
    current = sessions[run]
    text = '\n'.join(report(current))
    def scope(row):
        return tuple(row[k] for k in ('cpu', 'affinity', 'input_sha256'))
    def score(group):
        return min(r['median_ms'] for r in group if r['protocol'] == 'native'
                   and r['name'] in ('Sys AVX2 Myers', 'asm! AVX2 Myers', 'x86! AVX2 Myers'))
    best = score(current)
    for group in sessions.values():
        if group[-1]['utc'] >= current[-1]['utc'] or scope(group[0]) != scope(current[0]):
            continue
        if not any(r['protocol'] == 'matrix' for r in group):
            continue
        try:
            list(report(group))  # Incomplete or failed sessions cannot set records.
            previous = score(group)
        except ValueError:
            continue
        if previous <= best:
            return None
    return best, text


def paired_gain(rows, run, comparison):
    """Require all winning ABBA blocks, not just a fast individual sample."""
    current = [r for r in rows if r['run'] == run]
    pairs = [r for r in rows if r['run'] == comparison]
    text = '\n'.join(report(current))
    protocol = pairs[0]['protocol'] if pairs else None
    policies = {'--slide': ('right-only', 'slide', 4),
                '--stagger': ('equal-only', 'stagger', 4),
                '--frontier': ('fixed-right', 'frontier', 4),
                '--alphabet': ('myers', 'alphabet', 4),
                '--corridor': ('full', 'corridor', 4),
                '--windows': ('triangular', 'windows', 4),
                '--fusion': ('unfused', 'fused', 4),
                '--quads': ('hybrid triple', 'hybrid quad', 3)}
    if protocol not in policies:
        raise ValueError('unknown paired comparison')
    before, after, repeats = policies[protocol]
    expected = [before, after, after, before] * repeats
    if [r['name'] for r in pairs] != expected or any(
        r['protocol'] != protocol or r.get('n') != 51 or r.get('validation') != 'pairwise DP'
        or any(r[k] != current[0][k] for k in ('cpu', 'affinity', 'input_sha256'))
        for r in pairs
    ):
        raise ValueError('expected matching, validated paired comparison')
    times = [r['median_ms'] for r in pairs]
    for i in range(0, len(expected), 4):
        a, b, c, d = times[i:i+4]
        if b + c >= a + d:
            return None
    before, after = [median(r['median_ms'] for r in pairs if r['name'] == name)
                     for name in expected[:2]]
    if after >= before:
        return None
    return 100 * (1 - after/before), text, protocol


def archive(run, directory, comparison=None):
    with LOG.open() as f:
        rows = list(map(json.loads, f))
    result = record_run(rows, run)
    footer = None
    if result is not None:
        best, text = result
        tag = f'{best:.4f}ms'
    elif comparison and (gain := paired_gain(rows, run, comparison)):
        percent, text, protocol = gain
        tag = f'paired-{percent:.1f}pct'
        label = {'--slide': 'left boundary', '--stagger': 'mixed streams', '--frontier': 'score frontier', '--alphabet': 'alphabet scan', '--corridor': 'exact corridor', '--windows': 'overlapping windows', '--fusion': 'block fusion',
                 '--quads': '4 vs 3 streams'}[protocol]
        footer = f'Paired test: {label} · {percent:.1f}% less time'
    else:
        print('No new record or confirmed paired improvement.', file=sys.stderr)
        return
    directory.mkdir(parents=True, exist_ok=True)
    dest = directory / f'Form-Levenshtein-{tag}-{run[:12]}.mp4'
    if not dest.exists():
        from bounce import render
        with tempfile.TemporaryDirectory(dir=directory) as tmp:
            movie = Path(tmp) / 'race.mp4'
            render(movie, 1, None, 'both', text, footer)
            probe = subprocess.check_output(['ffprobe', '-v', 'error', '-select_streams', 'v:0',
                '-show_entries', 'stream=nb_frames', '-of', 'csv=p=0', movie], text=True)
            if probe.strip() != '960':
                raise ValueError('incomplete video')
            os.link(movie, dest)  # Atomic publication, never overwrite an existing video.
    print(dest, file=sys.stderr)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('run')
    parser.add_argument('--directory', type=Path, default=Path.home()/'Videos'/'Form-Levenshtein')
    parser.add_argument('--comparison', help='same-core --slide, --stagger, --frontier, --alphabet, --corridor, --windows, --quads or --fusion session ID')
    args = parser.parse_args()
    archive(args.run, args.directory, args.comparison)
