#!/usr/bin/env python3
"""Compile Rust via rustc or consume a MIR artifact, then check a Lean contract."""
import argparse
import hashlib
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def lower(text, name):
    # Never splice a compiler-provided identifier or literal into Lean source.
    require(re.fullmatch(r'[A-Za-z][A-Za-z0-9_]*', name), 'invalid contract name')
    matches = re.findall(r'^fn ' + name + r'\((.*?)\) -> ([^\n]+) \{\n(.*?)^\}$',
                         text, re.M | re.S)
    require(len(matches) == 1, f'missing or ambiguous function {name}')
    args, result, body = matches[0]
    params = args.split(', ')
    env = {}
    for i, p in enumerate(params, 1):
        require(p == f'_{i}: &str', f'open parameter: {p}')
        env[f'_{i}'] = ('str', f'x{i}')
    header, *blocks = re.split(r'^    bb(\d+)(?: \(cleanup\))?: \{\n', body, flags=re.M)
    for line in header.splitlines():
        require(not line or re.fullmatch(r'    (?:debug [^;]+ => _\d+|let (?:mut )?_\d+: [^\n]+);', line), line)
    graph = {}
    for label, block in zip(blocks[::2], blocks[1::2]):
        lines = block.strip().splitlines()
        require(label not in graph and lines[-1].strip() == '}', 'bad block')
        graph[label] = [s.strip() for s in lines[:-1]]
    seen = set()

    def walk(pc, state, stack):
        require(pc in graph and pc not in stack, f'open edge or loop: bb{pc}')
        seen.add(pc)
        state = state.copy()

        def read(key, ty):
            require(key in state and state[key][0] == ty, f'unbound {ty} {key}')
            return state[key][1]

        def jump(target):
            return walk(target, state, stack | {pc})

        # The value model copies a borrowed input. Reject reassignment or
        # borrowing a temporary instead of silently snapshotting an alias.
        for statement in graph[pc]:
            require(statement.split(' = ', 1)[0] not in env, 'mutable input')
        lines = graph[pc]
        for line in lines[:-1]:
            if m := re.fullmatch(r'(_\d+) = &(_\d+);', line):
                require(m[2] in env, 'borrow of temporary')
                state[m[1]] = ('ref', read(m[2], 'str'))
            elif m := re.fullmatch(r'(_\d+) = const (false|true);', line):
                state[m[1]] = ('bool', m[2])
            elif m := re.fullmatch(r'(_\d+) = const "([ -~]+)";', line):
                require(re.fullmatch(r"[a-zA-Z0-9_:./-]+", m[2]), "open string literal")
                state[m[1]] = ('str', '"' + m[2] + '"')
            elif m := re.fullmatch(r'_0 = (\[|\()(.+)(\]|\));', line):
                values = []
                for atom in m[2].split(', '):
                    op = re.fullmatch(r'(?:copy|move) (_\d+)', atom)
                    require(op, atom)
                    values.append(read(op[1], 'str'))
                array = m[1] == '['
                require(m[3] == (']' if array else ')'), line)
                ty = f'[&str; {len(values)}]' if array else '(' + ', '.join(['String'] * len(values)) + ')'
                state['_0'] = (ty, '[' + ', '.join(values) + ']')
            else:
                raise ValueError('open statement: ' + line)
        term = lines[-1]
        if term == 'return;':
            return read('_0', result)
        if m := re.fullmatch(r'goto -> bb(\d+);', term):
            return jump(m[1])
        if m := re.fullmatch(r'switchInt\(move (_\d+)\) -> \[0: bb(\d+), otherwise: bb(\d+)\];', term):
            return f'(if {read(m[1], "bool")} then {jump(m[3])} else {jump(m[2])})'
        if m := re.fullmatch(r'(_\d+) = <&str as PartialEq>::eq\(move (_\d+), move (_\d+)\) -> \[return: bb(\d+), unwind continue\];', term):
            state[m[1]] = ('bool', f'({read(m[2], "ref")} == {read(m[3], "ref")})')
            return jump(m[4])
        if m := re.fullmatch(r'(_\d+) = <str as ToOwned>::to_owned\(copy (_\d+)\) -> \[return: bb(\d+), unwind(?: continue|: bb\d+)\];', term):
            state[m[1]] = ('str', read(m[2], 'str'))
            return jump(m[3])
        raise ValueError('open terminator: ' + term)

    expression = walk('0', env, set())
    print(f'{name}: {len(seen)}/{len(graph)} blocks on normal paths', flush=True)
    binders = ' '.join(v for _, v in env.values())
    ty = 'Bool' if result == 'bool' else 'List String'
    return f'def {name} ({binders} : String) : {ty} := {expression}\n'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input', type=Path, help='Rust crate root or emitted .mir')
    parser.add_argument('--contract', type=Path, required=True)
    parser.add_argument('--function', action='append', required=True)
    parser.add_argument('--rustc-arg', action='append', default=[])
    args = parser.parse_args()
    if args.input.suffix == '.rs':
        data = subprocess.check_output(['rustc', '--edition=2024', '--crate-type=lib',
                                       *args.rustc_arg, '--emit=mir=-', str(args.input)])
    else:
        data = args.input.read_bytes()
    print('MIR sha256', hashlib.sha256(data).hexdigest(), flush=True)
    text = data.decode()
    defs = ''.join(lower(text, name) for name in args.function)
    contract = args.contract.read_text()
    require(contract.count('-- FORM_RUST_DEFS') == 1, 'missing contract insertion point')
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / 'RustContract.lean'
        path.write_text(contract.replace('-- FORM_RUST_DEFS', defs))
        subprocess.run(['lake', 'env', 'lean', '-DwarningAsError=true', str(path)],
                       cwd=ROOT, check=True)


if __name__ == '__main__':
    main()
