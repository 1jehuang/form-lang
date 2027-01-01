"""Replay the private browser assembly against the corresponding loaded PIE bytes.

``native.check`` still validates *all* ordinary code against the pinned sources.
Here the same build's .s files supply assembly operations and operands. The RX
segment supplies only the independent byte list. Form assembles the former,
checks the latter and instantiates Machine.form's RAM-decoding execution law.
Required lowering jobs check rfRaster paths including the idle rfOverlay
and rfPublish calls, the brPixel CALL, and both brFill continuations.
The ELF reader, assembly quotation and placement in this adapter are trusted.
There is no general proof of source lowering, the loader or a physical CPU.
"""
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from hashlib import sha256
from pathlib import Path
import re
import subprocess
import tempfile

from . import native, proof_sources

ROOT = Path(__file__).resolve().parents[1]
FORM = ROOT / 'form'
# Reviewed Machine.form and transitive libraries, including the independent
# decoder, assembly interpreter and execution theorem. Separate from the
# architecture pin, which fixes the ordinary source and procedure inventory.
PIN = 'ef2c2ea9a3ba2ed8adb9c05cec2d322cc4407b6b6c04192223514bdecb94393b'
require = native.require

# (SystemInstruction operation, length) for the ordinary SysV assembly
# vocabulary. No opcode bytes occur in the assembly reader.
FIXED = {
    'pushq %rbp': ('x', 1), 'movq %rsp,%rbp': ('Q', 3), 'leave': ('O', 1), 'ret': ('y', 1),
    'addq %rcx,%rax': ('A', 3), 'andq %rcx,%rax': ('B', 3), 'cmpq %rcx,%rax': ('D', 3),
    'cmovbq %rdx,%rax': ('E', 4), 'divq %rcx': ('F', 3), 'imulq %rcx,%rax': ('G', 4),
    'movq %rdx,%rax': ('R', 3), 'orq %rcx,%rax': ('w', 3), 'subq %rcx,%rax': ('0', 3),
    'salq %cl,%rax': ('1', 3), 'shrq %cl,%rax': ('2', 3), 'xorq %rcx,%rax': ('3', 3),
    'xorl %edx,%edx': ('4', 2),
}
ARGS = ('rdi', 'rsi', 'rdx', 'rcx', 'r8', 'r9')
MOVES = dict(zip((*ARGS, 'rax'), ('STU', 'VWX', 'YZa', 'bcd', 'efg', 'hij', 'klm')))
BRANCHES = dict(zip(('jmp', 'je', 'jne', 'jb', 'ja', 'jbe', 'jae'), 'HIJKLMN'))
MEMORY = {
    'movzbq (%rax),%rax': ('n', 4), 'movzwq (%rax),%rax': ('o', 4),
    'movl (%rax),%eax': ('p', 2), 'movq (%rax),%rax': ('q', 3),
    'movb %cl,(%rax)': ('r', 2), 'movw %cx,(%rax)': ('s', 3),
    'movl %ecx,(%rax)': ('t', 2), 'movq %rcx,(%rax)': ('u', 3),
}


@dataclass(frozen=True)
class Site:
    op: str
    size: int
    digits: bytes = b''
    target: str = ''


def displacement(op, prefix, n):
    width = 1 if -128 <= n <= 127 else 4
    return Site(op, prefix + width, n.to_bytes(width, 'little', signed=True))


def instruction(line):
    if line in FIXED:
        return Site(*FIXED[line])
    if m := re.fullmatch(r'subq \$ *(\d+),%rsp', line):
        return displacement('z', 3, int(m[1]))
    if m := re.fullmatch(r'(j\w+) (\.L\d+_\w+)', line):
        return Site(BRANCHES[m[1]], 2, target=m[2])
    if m := re.fullmatch(r'call (fk_[0-6]_\w+)', line):
        return Site('C', 5, target=m[1])
    if m := re.fullmatch(r'leaq (\w+)\(%rip\),%rax', line):
        return Site('P', 7, target=m[1])
    if m := re.fullmatch(r'movq -(\d+)\(%rbp\),%(\w+)', line):
        return displacement(MOVES[m[2]][0], 3, -int(m[1]))
    if m := re.fullmatch(r'movq %(\w+),-(\d+)\(%rbp\)', line):
        reg, offset = m[1], int(m[2])
        if reg == 'rax':
            return displacement('m', 3, -offset)
        require(offset == 8 * (ARGS.index(reg) + 1), 'wrong argument home')
        return Site(MOVES[reg][2], 4)
    if m := re.fullmatch(r'movq \$(0x[0-9a-fA-F]+|\d+),%(\w+)', line):
        x = int(m[1], 0)
        require(0 <= x < 2**64, 'invalid immediate')
        small = x < 2**31 or x >= 2**64 - 2**31
        return Site(MOVES[m[2]][1], 7 if small else 10, x.to_bytes(8, 'little')[:4 if small else 8])
    if m := re.search(r'(\d+)\(%rax\)', line):
        op, base = MEMORY[line[:m.start(1)] + line[m.end(1):]]
        n = int(m[1])
        return displacement(op, base, n) if n else Site(op, base)
    raise ValueError(f'unexpected ordinary assembly: {line}')


def placed(lines, origin, elf):
    """Relax local transfers from assembly labels, never from branch bytes."""
    labels, code = {}, []
    for line in lines:
        if re.fullmatch(r'\.L\d+_\w+:', line):
            require(line[:-1] not in labels, 'duplicate local label')
            labels[line[:-1]] = len(code)
        else:
            code.append(instruction(line))
    require(''.join(x.op for x in code[:3]) == 'xQz', 'expected ordinary prologue')
    while True:
        pc = [origin]
        for site in code:
            pc.append(pc[-1] + site.size)
        changed = False
        for i, site in enumerate(code):
            if not site.target:
                continue
            if site.target.startswith('.'):
                target = pc[labels[site.target]]
            else:
                target = elf.globals[site.target].addr
            delta = target - pc[i + 1]
            if site.size == 2 and not -128 <= delta <= 127:
                code[i] = Site(site.op, 5 if site.op == 'H' else 6, target=site.target)
                changed = True
            else:
                digits = delta.to_bytes(1 if site.size == 2 else 4, 'little', signed=True)
                code[i] = Site(site.op, site.size, digits, site.target)
        if not changed:
            return code


@dataclass(frozen=True)
class Procedure:
    name: str
    code: list[Site]
    data: bytes


def procedures(image, program, assembly, pin):
    """Walk the original --assembly-set files and RX segment in lockstep."""
    elf = native.Image(image)
    rx = elf.mapping(program.base, len(program.text), 5)
    offset = rx.offset + program.base - rx.addr
    header = re.compile(r'(?m)^\.globl (\w+)\n\.globl (fk_[0-6]_\1)\n\1:\n\2:\n')
    boundary = re.compile(r'(?m)^\.(?:text|section \.rodata)$')
    procs, pc = [], 0
    for module in pin.split()[1:]:
        source = (assembly / (module + '.s')).read_text('ascii')
        for match in header.finditer(source):
            name, alias = match.groups()
            require(program.starts.get(name) == pc, f'assembly extent differs at {name}')
            start = program.base + pc
            elf.expect(name, start, '.text')
            elf.expect(alias, start, '.text')
            end = boundary.search(source, match.end())
            body = source[match.end():end.start() if end else None]
            try:
                code = placed(body.splitlines(), start, elf)
            except (KeyError, ValueError, OverflowError) as e:
                raise ValueError(f'{name}: invalid checked assembly: {e}') from e
            size = sum(s.size for s in code)
            # Read the entire interval, not a decoder's concatenated sites.
            procs.append(Procedure(name, code, native.span(image, offset + pc, size)))
            pc += size
    require(pc == len(program.text) and [p.name for p in procs] == list(program.starts)
            and {'brPixel', 'brFill', 'brPaint'} <= program.starts.keys(),
            'incomplete assembly or ordinary RX coverage')
    return procs


def digit(n):
    require(0 <= n < 256, 'expected a byte')
    return f'ib{n:02x}'


def nested(heads, tail):
    parts = list(heads)
    return ' ('.join([*parts, tail]) + ')' * len(parts)


def frame_size(proc):
    size = proc.code[2].digits
    return f'encS{8 * len(size)} ' + ' '.join(map(digit, size))


def arguments(site, frame):
    mode = {0: 'Bare', 1: 'Byte', 4: 'Word', 8: 'Wide'}[len(site.digits)]
    if site.op in 'UXadgj':
        mode = 'Home8'
    return ' '.join([f'lc{mode}', frame, *map(digit, site.digits)])


def piece(out, index, name, code, data, prior, frame, after, prefix):
    """Separate checked operations, operand fields, and original RX octets."""
    fields, shapes = [], []
    for site in code:
        args = arguments(site, frame)
        fields.append(f'lcData ({args})')
        site_term = f'(bmSite so_{site.op} ({args}))'
        rule = 'vpBegin' if site.op in 'xQ' else 'vpNew' if site.op == 'z' else 'vpNormal'
        carry = '' if rule == 'vpNormal' else ' ' + prior
        shapes.append(f'{rule} {site_term}{carry} decide')

    # Name suffixes every five sites. Otherwise implicit arguments repeat
    # full images quadratically and overflow Form's action frame.
    right = f'(vpMark zero {frame} {after})'
    p, d, proof = 'lrNil', 'lcEnd', f'vpEmpty dcReject {right}'
    for j in reversed(range(0, len(code), 5)):
        tag = f'{index}_{j}'
        plan, args, shape = f'{prefix}pp{tag}', f'{prefix}dd{tag}', f'{prefix}cc{tag}'
        ops = nested((f'lrNext so_{s.op}' for s in code[j:j+5]), p)
        print(f'def {plan} : LrOps := {ops}', file=out)
        print(f'def {args} : LcFields := {nested(fields[j:j+5], d)}', file=out)
        left = f'(vpMark zero {frame if j else prior} {frame})'
        print(f'theorem {shape} : VpPiece dcReject (bmImage {plan} {args}) {digit(len(code)-j)} '
              f'{left} {right} := {nested(shapes[j:j+5], proof)}', file=out)
        p, d, proof = plan, args, shape

    image = f'(bmImage {p} {d})'
    text, claim, extent = f'{prefix}text_{name}', f'{prefix}piece_{name}', f'{prefix}bytes_{name}'
    n = digit(len(code))
    print(f'def {text} : NList := ' + nested((f'ic{b:02x}' for b in data), 'nil'), file=out)
    print(f'theorem {extent} : Eq NList (seText {image}) {text} := refl NList {text}', file=out)
    print(f'theorem {claim} : BmPiece {image} {p} {text} {n} {left} {right} :=\n'
          f'  bmPiece {p} {d} {text} {n} {left} {right} (refl LrOps {p}) {extent} {proof}', file=out)
    return image, p, text, n, claim


def tree(op, terms):
    if len(terms) == 1:
        return terms[0]
    mid = len(terms) // 2
    return f'({op} {tree(op, terms[:mid])} {tree(op, terms[mid:])})'


def quote(work, job, procs, *, prefix=''):
    """One contiguous image per check. No artificial returns at proof cuts."""
    frames = ['zero'] + [f'{prefix}bk{i}' for i in range(len(procs))] + ['zero']
    base = f'Frames{job}'
    with (work / f'{base}.form').open('w', encoding='ascii') as out:
        print('import Digits', file=out)
        for proc, k in zip(procs, frames[1:]):
            print(f'def {k} : Nat := {frame_size(proc)}', file=out)

    parts = []
    for i, proc in enumerate(procs):
        prior, frame, after = frames[i:i+3]
        offset = 0
        # Keep both site and byte terms comfortably below the parser depth.
        for j in range(0, len(proc.code), 160):
            code = proc.code[j:j+160]
            end = offset + sum(site.size for site in code)
            path = work / f'Part{job}_{len(parts)}.form'
            with path.open('w', encoding='ascii') as out:
                print(f'import {base}', file=out)
                parts.append(piece(out, len(parts), f'{proc.name}_{j}', code, proc.data[offset:end],
                                   frame if j else prior, frame, after if end == len(proc.data) else frame, prefix))
            offset = end
        require(offset == len(proc.data), f'incomplete piece coverage: {proc.name}')

    # The conclusion fixes the ordered image, assembly tape, actual text
    # and site count. bmJoin checks each adjacent pair before bmVerify.
    joins = ('seAppend', 'sjConcat', 'siJoin', 'add', 'bmJoin')
    image, plan, text, n, proof = (tree(op, terms) for op, terms in zip(joins, zip(*parts)))
    root = work / f'Job{job}.form'
    with root.open('w', encoding='ascii') as out:
        for i in range(len(parts)):
            print(f'import Part{job}_{i}', file=out)
        print(f'theorem verified{job} : BmVerified {image} {plan} {text} {n} := bmVerify {proof}', file=out)
    return root, [part[-1] for part in parts] + [f'verified{job}']


def stage(work, source):
    """Form requires regular sibling modules. Never resolve imports from cwd."""
    libraries = (ROOT / 'FormLang', ROOT / 'scripts/kernel/access')
    files, pending = {}, [source / 'Machine.form']
    while pending:
        path = pending.pop()
        if path.name in files:
            continue
        raw = files[path.name] = path.read_bytes()
        for name in re.findall(r'(?m)^import (\w+)$', raw.decode()):
            # Shared system words and RAM must be the very same staged
            # modules as in Display, not a later read of the checkout.
            if name in proof_sources.LIBRARY_NAMES:
                pending.append(source / (name + '.form'))
                continue
            choices = [p for lib in libraries if (p := lib / (name + '.form')).is_file()]
            require(len(choices) == 1, f'missing or ambiguous machine library: {name}')
            pending.append(choices[0])
    digest = sha256()
    for name, raw in sorted(files.items()):
        digest.update(name.encode('ascii') + b'\0' + raw + b'\0')
        (work / name).write_bytes(raw)
    require(digest.hexdigest() == PIN, 'machine correspondence proof closure differs from review')
    with (work / 'Digits.form').open('w', encoding='ascii') as out:
        print('import Machine', file=out)
        for i in range(256):
            print(f'def ic{i:02x} : NList -> NList := cons {digit(i)}', file=out)


def batches(procs):
    # Bound Form's 1 MiB import closure and action budget. Never split an
    # instruction or introduce a new entry assumption to fit a proof job.
    batch, sites, size = [], 0, 0
    for p in procs:
        if batch and (sites + len(p.code) > 2100 or size + len(p.data) > 9200 or len(batch) == 48):
            yield batch
            batch, sites, size = [], 0, 0
        batch.append(p)
        sites += len(p.code)
        size += len(p.data)
    if batch:
        yield batch


def verify(job):
    root, claims = job
    result = subprocess.run([FORM, '--check', root], cwd=root.parent, env={}, timeout=90,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    log = result.stdout.splitlines()
    require(result.returncode == 0 and 'axioms:' not in result.stdout,
            f'Form rejected machine correspondence in {root.name}:\n' + result.stdout[-700:])
    for name in claims:
        require(log.count(f'checked {name} by term') == 1, f'missing or repeated machine claim: {name}')


def check(image, directory, pin):
    """Require all three checks on one private link before publication."""
    from . import lowering_proof  # consumes the same Procedure quotation

    image, directory = bytes(image), Path(directory).resolve()
    program = native.check(image, directory, pin)
    procs = procedures(image, program, directory.parent / 'assembly', pin)
    groups = list(batches(procs))
    require([p.name for group in groups for p in group] == list(program.starts), 'incomplete job partition')
    with tempfile.TemporaryDirectory(prefix='machine-', dir=directory.parent) as tmp:
        work = Path(tmp)
        stage(work, directory)
        # The semantic roots share private staged libraries and are isolated
        # from the concurrently checked machine batches.
        lower = work / 'lower'
        lower.mkdir()
        stage(lower, directory)
        jobs = [quote(work, i, group) for i, group in enumerate(groups)]
        with ThreadPoolExecutor(max_workers=4) as workers:
            endpoint = workers.submit(lowering_proof.check, lower, directory, pin, procs)
            list(workers.map(verify, jobs))
            endpoint.result()
    return program
