#!/usr/bin/env python3
"""Run `python3 scripts/check-experiment-imports.py` from any directory (Python 3.11+).

Traverse source imports from every lakefile.toml library root and executable root,
using the project's Lean `--src-deps` parser. No build or existing oleans needed.
Tests: python3 scripts/test-experiment-imports.py. Exit 0 = clean, 1 = forbidden
path, 2 = check could not complete. Assumes the current single source tree and
standard Lean toolchain. Does not traverse toolchain modules, run elaborators,
validate Lean bodies, or inspect native code, generated files, or dynamic loads.
This is a root-reachability check, not a scan of every file in a library glob.
"""
import argparse
from collections import deque
import os
from pathlib import Path
import subprocess
import sys
import tomllib


def check(repo):
    config = tomllib.loads((repo / 'lakefile.toml').read_text())
    if config.get('srcDir', '.') != '.' or config.get('require'):
        raise ValueError('unsupported package source layout or external dependencies')
    queue = deque()
    for kind in ('lean_lib', 'lean_exe'):
        for target in config.get(kind, []):
            if target.get('srcDir', '.') != '.':
                raise ValueError('unsupported target srcDir')
            roots = (target.get('roots', [target['name']]) if kind == 'lean_lib'
                     else [target.get('root', target['name'])])
            for root in roots:
                queue.append([Path(*root.split('.')).with_suffix('.lean')])
    if not queue:
        raise ValueError('no library or executable roots')
    seen = set()
    env = {**os.environ, 'LEAN_SRC_PATH': str(repo)}
    while queue:
        chain = queue.popleft()
        path = chain[-1]
        if path in seen:
            continue
        seen.add(path)
        if path == Path('FormLang/Experiments.lean') or Path('FormLang/Experiments') in path.parents:
            print('Forbidden import: ' + ' -> '.join('.'.join(p.with_suffix('').parts) for p in chain), file=sys.stderr)
            return 1
        if not (repo / path).is_file():
            raise ValueError(f'missing Lean source: {path}')
        deps = subprocess.run(['lean', '--src-deps', str(path)], cwd=repo, env=env,
                              stdout=subprocess.PIPE, text=True, check=True)
        for line in deps.stdout.splitlines():
            source = Path(os.path.abspath(repo / line))
            if source.is_relative_to(repo):
                queue.append(chain + [source.relative_to(repo)])
    print(f'Clean: checked {len(seen)} reachable local Lean sources.')
    return 0


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--repo', type=Path, default=Path(__file__).resolve().parents[1])
    try:
        sys.exit(check(parser.parse_args().repo.resolve()))
    except (OSError, ValueError, KeyError, subprocess.CalledProcessError) as exc:
        print(f'Import check incomplete: {exc}', file=sys.stderr)
        sys.exit(2)
