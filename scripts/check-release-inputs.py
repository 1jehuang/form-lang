#!/usr/bin/env python3
"""Read-only provenance audit. Does not check proofs or authorize releases."""
from functools import cache
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
CATALOG = 'config/runtime-policies.json'
TOY = 'demo-copy/toy-v6/exact-scope'
# Original toy object serialized with json.dumps(sort_keys=True).
TOY_METADATA = 'f2fab0a05581f2cde76bc9cc1a2be112c9cbb3fca4d929263c591219aa16ffd7'
LEGACY = [f'FormLang/Release{s}.form' for s in
          ('Witness', 'Demo', 'Rules', 'ToyCost', 'Toy', '', 'Memory', 'Data')]
LEGACY += [CATALOG, 'bootstrap/release.form']
STEM = r'[A-Za-z][A-Za-z0-9_]{0,79}'
QUALIFIED = rf'({STEM})\.{STEM}'
DIGEST = r'[0-9a-f]{64}'


def require(ok, message):
    if not ok:
        raise ValueError(message)


def unique(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, f'duplicate key: {key}')
        result[key] = value
    return result


def checkout(path):
    file = ROOT / path
    require(not file.parent.is_symlink() and not file.is_symlink() and file.is_file(),
            f'not a regular checkout file: {path}')
    return file.read_bytes()


def git(*args):
    return subprocess.run(['git', '--no-replace-objects', *args], cwd=ROOT,
                          check=True, stdout=subprocess.PIPE).stdout


@cache
def reviewed(rev, path, digest):
    entry = git('ls-tree', rev, '--', path)
    require(entry.startswith((b'100644 blob ', b'100755 blob ')),
            f'not a regular file at {rev}: {path}')
    data = git('cat-file', 'blob', f'{rev}:{path}')
    require(hashlib.sha256(data).hexdigest() == digest, f'stale pin: {path}')
    require(checkout(path) == data, f'checkout differs from {rev}: {path}')
    return data


def closure(root, sources):
    seen = set()
    active = set()
    stack = [(root, False)]
    while stack:
        name, leaving = stack.pop()
        if leaving:
            active.remove(name)
            seen.add(name)
            continue
        if name in seen:
            continue
        require(name not in active, f'import cycle: {name}')
        require(name in sources, f'unpinned import or root: {name}')
        active.add(name)
        stack.append((name, True))
        for line in sources[name].decode().split('\n'):
            if re.match(r'\s*import\b', line):
                match = re.fullmatch(rf'import ({STEM})', line)
                require(match, f'malformed import in {name}: {line!r}')
                stack.append((match[1], False))
    return sorted(seen)


def check_spec(rev, key, spec, core):
    fields = {'policy', 'architecture', 'scope', 'runtime', 'metrics', 'assumptions', 'proofs', 'inputs'}
    require(re.fullmatch(r'[A-Za-z0-9_./-]+', key) and isinstance(spec, dict)
            and set(spec) == fields, f'invalid registry entry: {key}')
    for field in ('metrics', 'assumptions', 'proofs', 'inputs'):
        items = spec[field]
        require(isinstance(items, list) and items and all(
            isinstance(item, str) and item.strip() for item in items), f'{key}: invalid {field}')
    require(isinstance(spec['runtime'], bool) and isinstance(spec['scope'], str)
            and spec['scope'].strip(), f'{key}: invalid runtime or scope')
    policy = re.fullmatch(QUALIFIED, spec['policy'])
    require(policy, f'{key}: invalid policy')
    require(re.fullmatch(STEM, spec['architecture']), f'{key}: invalid architecture')
    require(len(spec['proofs']) <= 32 and len(spec['inputs']) <= 123,
            f'{key}: larger than the native registry bounds')
    require('Witness' not in (s[66:] for s in spec['inputs']), f'{key}: reserved root name')
    images = set()
    for proof in spec['proofs']:
        match = re.fullmatch(rf'({DIGEST})  {QUALIFIED}', proof)
        require(match and match[2] == policy[1], f'{key}: invalid proof: {proof}')
        require(match[1] not in images, f'{key}: ambiguous image: {proof}')
        images.add(match[1])
    sources = {}
    for pin in spec['inputs']:
        match = re.fullmatch(rf'({DIGEST})  ({STEM})', pin)
        require(match, f'{key}: invalid input: {pin}')
        digest, stem = match.groups()
        require(stem not in sources, f'{key}: duplicate input: {stem}')
        sources[stem] = reviewed(rev, f'FormLang/{stem}.form', digest)
    require(core <= sources.keys(), f'{key}: missing pinned release semantics')
    require(sum(map(len, sources.values())) < 1048576, f'{key}: closure exceeds host limit')
    require(list(sources) == closure(policy[1], sources),
            f'{key}: inputs are not the exact sorted import closure')


def main():
    # The bootstrap and publisher consume this exact record. A bare digest,
    # a different filename or a second line is not a pin for this checker.
    digest = hashlib.sha256(checkout('form')).hexdigest()
    require(checkout('bootstrap/form.sha256') == f'{digest}  form\n'.encode('ascii'),
            'bootstrap/form.sha256 must match the exact output of sha256sum form')
    host = unique(line.split(' ', 1) for line in checkout('bootstrap/host.txt').decode().splitlines())
    rev = host['577']
    require(re.fullmatch('[0-9a-f]{40}', rev) and git('cat-file', '-t', rev) == b'commit\n',
            'host 577 must identify a commit')
    files = {}
    for i, path in enumerate(LEGACY, 170):
        require(host[str(i)] == path, f'unexpected host path at {i}')
        files[path] = reviewed(rev, path, host[str(i + 10)])
    require(host['469'] == 'demoArch' and host['470'] == 'FormLang/ReleaseSeal.form',
            'unexpected toy architecture or release seal')
    reviewed(rev, host['470'], host['480'])
    core = {Path(host[str(i)]).stem for i in (175, 176, 177, 470)}
    catalog = json.loads(files[CATALOG].decode(), object_pairs_hook=unique)
    require(isinstance(catalog, dict) and TOY in catalog, 'missing toy spec')
    toy = json.dumps(catalog.pop(TOY), sort_keys=True).encode()
    require(hashlib.sha256(toy).hexdigest() == TOY_METADATA, 'changed toy metadata')
    require(catalog, 'missing reviewed non-toy specs')
    for key, spec in catalog.items():
        check_spec(rev, key, spec, core)
    print(f'Release input provenance matches {rev}: toy and {len(catalog)} additional specs')


if __name__ == '__main__':
    try:
        main()
    except (ValueError, TypeError, KeyError, OSError, RecursionError, subprocess.CalledProcessError) as error:
        sys.exit(f'release inputs: {error}')
