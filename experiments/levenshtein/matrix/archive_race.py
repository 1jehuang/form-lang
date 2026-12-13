"""Render a new full-session Form record once, without modifying old races."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
from collections import defaultdict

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


def archive(run, directory):
    with LOG.open() as f:
        result = record_run(map(json.loads, f), run)
    if result is None:
        print('No new Form record on this core.', file=sys.stderr)
        return
    best, text = result
    directory.mkdir(parents=True, exist_ok=True)
    dest = directory / f'Form-Levenshtein-{best:.4f}ms-{run[:12]}.mp4'
    if not dest.exists():
        from bounce import render
        with tempfile.TemporaryDirectory(dir=directory) as tmp:
            movie = Path(tmp) / 'race.mp4'
            render(movie, 1, None, 'both', text)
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
    args = parser.parse_args()
    archive(args.run, args.directory)
