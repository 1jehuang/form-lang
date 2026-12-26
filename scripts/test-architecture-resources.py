#!/usr/bin/env python3
"""Mutate body and flow together so only the resource obligation can fail."""
from hashlib import sha256
import os
from pathlib import Path
import subprocess
import sys
import tempfile

FORM = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else Path(__file__).resolve().parents[1] / 'form'
ZERO = 'ret (n 0x0)'
BAD = 'declaration ArchResource_use failed type checking'


def digest(text):
    return sha256(text.encode()).hexdigest()


def proc(name, args, body, plan, spec='', effect='-----', calls=''):
    source = f'proc {name} {args}\n{body}\nend\n'
    row = f'proc {name} {len(args.split())} {effect}/{effect}'
    rows = [row + (' ' + calls if calls else ''), f'flow {name} : {plan}']
    if spec:
        rows.append(f'resource {name} {spec}')
    return source, rows


def exercise(work):
    def run(profile, reject=None, modules="A", root="A"):
        (work / 'Model.form').write_text(profile)
        args = [FORM, '--check', '--architecture', f'2:{digest(profile)} {modules}', work / f'{root}.form']
        out = work / 'previous.s'
        if reject:
            out.write_bytes(b'previous output')
            args[1] = '--assembly'
            args.append(out)
        result = subprocess.run(args, cwd=work, capture_output=True, text=True, timeout=15)
        log = result.stdout + result.stderr
        local = "use" if root == "A" else "peer"
        if reject:
            if out.read_bytes() != b'previous output':
                raise AssertionError(('clobbered output', profile))
            if result.returncode != 1 or reject not in result.stderr:
                raise AssertionError((profile, reject, log))
        elif result.returncode or (f'\nresource {local} ' in profile and f'checked ArchResource_{local} ' not in log):
            raise AssertionError((profile, log))

    def case(spec, body, plan, effect='-----', calls='', peers=(), reject=None):
        units = [proc('use', 'p q', body, plan, spec, effect, calls), *peers]
        source = 'system implements Model\n' + ''.join(s for s, _ in units)
        (work / 'A.form').write_text(source)
        stamp = digest(f'A\0{source}\0')
        header = f'architecture 2\nmodule A {stamp}\n'
        rows = [r + '\n' for _, rs in units for r in rs]
        run(header + ''.join(r for r in rows if not r.startswith('resource ')))
        run(header + ''.join(rows), reject)

    for spec in ('0 view 0x8', '7 view 0x8', '1 view 0x0', '1 view 0x08', '1 edit 0xA',
                 '1 view 0x10000000000000000', '1 read 0x8', '1 view 0x8 ghost frame',
                 '1 view 0x8\nresource use 1 edit 0x8'):
        case(spec, 'return 0', ZERO, reject='resource')

    load = 'v = load64 p 0\nreturn v'
    read = 'read64 x1 (n 0x0) (fun (v : V) => ret v)'
    store = 'store64 p 1 0\nreturn 0'
    write = f'write64 x1 (n 0x0) (n 0x1) ({ZERO})'
    case('1 view 0x8', store, write, '-w---', reject=BAD)
    case('1 edit 0x8', store, write, '-w---')
    case('1 view 0x8', 'return p', 'ret x1', reject=BAD)
    case('1 view 0x8', 'local v\n' + load.replace(' p ', ' q '), read.replace('x1', 'x2'), 'r----', reject=BAD)
    for offset, reject in [('8', None), ('9', BAD), ('q', BAD)]:
        delta = 'x2' if offset == 'q' else f'(n 0x{offset})'
        case('1 view 0x10', f'local a v\na = p + {offset}\n' + load.replace(' p ', ' a '),
             read.replace('x1', f'(plus x1 {delta})'), 'r----', reject=reject)
    case('1 view 0x8', 'local v\n' + load.replace('p 0', 'p 1'),
         read.replace('0x0', '0x1'), 'r----', reject=BAD)

    # Compare as mathematical byte ends. A modular comparison would
    # accept the second and fourth access even though base+offset+8 wraps.
    for offset, size, reject in [('0x7ffffffffffffff8', '0x8000000000000000', None),
                                 ('0xfffffffffffffff8', '0xffffffffffffffff', BAD),
                                 ('0xfffffffffffffff7', '0xffffffffffffffff', None),
                                 ('0xffffffffffffffff', '0x8', BAD)]:
        case(f'1 view {size}', f'local a v\na = p + {offset}\n' + load.replace(' p ', ' a '),
             read.replace('x1', f'(plus x1 (n {offset}))'), 'r----', reject=reject)

    probe = proc('checkptr', 'a b c', 'return 1', 'ret (n 0x1)')
    for mode, ptr, size, flag, test, reject in [
        ('read', 'p', 8, 0, 'f', None), ('write', 'p', 8, 1, 'f', None),
        ('read', 'q', 8, 0, 'f', BAD), ('read', 'p', 7, 0, 'f', BAD),
        ('write', 'p', 8, 0, 'f', BAD), ('read', 'p', 8, 0, 'q', BAD),
        ('read', 'p', 8, 0, 'invert', BAD),
    ]:
        action, term, effect = (load, read, 'r----') if mode == 'read' else (store, write, '-w---')
        left, right = (ZERO, term) if test != 'invert' else (term, ZERO)
        cond = 'q' if test == 'q' else 'f'
        op = '!=' if test == 'invert' else '=='
        base = 'x1' if ptr == 'p' else 'x2'
        body = f'''local f v
f = call checkptr {ptr} {size} {flag}
if {cond} {op} 0 goto denied
{action}
denied:
return 0'''
        plan = (f'c1 {base} (n 0x{size}) (n 0x{flag}) (fun (f : V) => '
                f'eq {"x2" if cond == "q" else "f"} (n 0x0) ({left}) ({right}))')
        case(f'1 {mode} 0x8 checkptr probe', body, plan, effect, 'checkptr', [probe], reject)

    drop = proc('drop', 'a', 'return 0', ZERO)
    release = 'call drop p\nreturn 0'
    consume = f'c1 x1 (fun (z : V) => {ZERO})'
    owner = '1 own 0x8 drop release'
    case(owner, release, consume, calls='drop', peers=[drop])
    case('1 own 0x8', 'return 0', ZERO, reject=BAD)
    case(owner, release.replace('drop p', 'drop q'), consume.replace('x1', 'x2'),
         calls='drop', peers=[drop], reject=BAD)
    case(owner, 'call drop p\n' + release, f'c1 x1 (fun (u : V) => {consume})',
         calls='drop', peers=[drop], reject=BAD)
    case(owner, 'local v\ncall drop p\n' + load, f'c1 x1 (fun (u : V) => {read})',
         'r----', 'drop', [drop], BAD)
    case(owner, 'if q == 0 goto skip\n' + release + '\nskip:\nreturn 0',
         f'eq x2 (n 0x0) ({ZERO}) ({consume})', calls='drop', peers=[drop], reject=BAD)

    case('1 view 0x8', release, consume, calls='drop', peers=[drop], reject='resource')
    edit = proc('peer', 'a', 'return 0', ZERO, '1 edit 0x8')
    case('1 view 0x8 peer lend', 'call peer p\nreturn 0', consume,
         calls='peer', peers=[edit], reject='architecture resource contract')
    for width, reject in [('0x8', None), ('0x4', BAD)]:
        peer = proc('peer', 'a', 'return 0', ZERO, '1 view 0x8')
        case(f'1 view {width} peer lend', 'call peer p\nreturn 0', consume,
             calls='peer', peers=[peer], reject=reject)
    for width, reject in [('0x8', None), ('0x10', BAD)]:
        peer = proc('peer', 'p', release, consume, owner, calls='drop')
        case(f'1 own {width} peer handoff', 'call peer p\nreturn 0', consume,
             calls='peer', peers=[peer, drop], reject=reject)


    alias = 'local a v\na = p + 8\n'
    addr = '(plus x1 (n 0x8))'
    case('1 edit 0x10', alias + 'return a', f'ret {addr}', reject=BAD)
    case('1 edit 0x10', alias + 'store64 p a 0\nreturn 0',
         write.replace('(n 0x1)', addr), '-w---', reject=BAD)
    case('1 own 0x10 drop release', alias + 'call drop p\n' + load.replace(' p ', ' a '),
         f'c1 x1 (fun (u : V) => {read.replace("x1", addr)})', 'r----', 'drop', [drop], BAD)

    peer = proc('peer', 'p', release, consume, owner, calls='drop')
    give = 'call peer p\nreturn 0'
    for other, term, reject in [(give, consume, None), ('return 0', ZERO, BAD)]:
        case('1 own 0x8 peer handoff', 'if q == 0 goto alt\n' + give + '\nalt:\n' + other,
             f'eq x2 (n 0x0) ({term}) ({consume})', calls='peer', peers=[peer, drop], reject=reject)

    revoke = proc('invalidate', '', 'return 0', ZERO)
    for action, term, reject in [('return 0', ZERO, None), (load, read, BAD)]:
        body = ('local f v\nf = call checkptr p 8 0\nif f == 0 goto denied\n'
                'call invalidate\n' + action + '\ndenied:\nreturn 0')
        plan = ('c1 x1 (n 0x8) (n 0x0) (fun (f : V) => '
                f'eq f (n 0x0) ({ZERO}) (c2 (fun (z : V) => {term})))')
        case('1 read 0x8 checkptr probe invalidate revoke', body, plan,
             'r----' if reject else '-----', 'checkptr invalidate', [probe, revoke], reject)

    # Resolve the target after the caller, checking both module roots.
    for mode, offset, reject in [('view', 8, None), ('view', 9, BAD),
                                 ('edit', 8, 'architecture resource contract')]:
        caller = proc('use', 'p q', alias.replace('8', str(offset)) + give.replace('peer p', 'peer a'),
                      consume.replace('x1', addr.replace('8', str(offset))), '1 view 0x10 peer lend', calls='peer')
        target = proc('peer', 'a', 'return 0', ZERO, f'1 {mode} 0x8')
        rows = ['architecture 2']
        for name, (text, declarations) in [('A', caller), ('B', target)]:
            source = 'system implements Model\n' + text
            (work / f'{name}.form').write_text(source)
            stamp = digest(f'{name}\0{source}\0')
            rows.extend([f'module {name} {stamp}', *declarations])
        for root in 'AB':
            run('\n'.join(r for r in rows if not r.startswith('resource ')) + '\n', None, 'A B', root)
            run('\n'.join(rows) + '\n', reject, 'A B', root)


if __name__ == '__main__':
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
        exercise(Path(tmp).resolve())
    print('architecture resources: probes, bounded access, release, lend and handoff checked')
