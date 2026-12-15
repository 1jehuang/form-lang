"""Frame .form proofs for native checking. Only affine claims refer to code."""
import re
import stat
from dataclasses import dataclass

MAX_TEXT = 131072


@dataclass(frozen=True)
class Term:
    source: bytes


@dataclass(frozen=True)
class Affine:
    source: bytes


def declarations(data):
    """Join indented continuations only inside proof declarations."""
    pending = []
    for raw in data.splitlines():
        line = raw.partition(b'#')[0].strip()
        if not line:
            continue
        keyword = line.split(None, 1)[0]
        if pending and raw[:1] in (b' ', b'\t') and keyword not in (b'def', b'theorem', b'import'):
            pending.append(line)
            continue
        if pending:
            yield b' '.join(pending)
            pending.clear()
        if keyword in (b'def', b'theorem'):
            pending.append(line)
        else:
            yield line
    if pending:
        yield b' '.join(pending)


def resolve(source, data):
    """Collect explicit term imports before the first local declaration.

    Only sibling proof modules are eligible. Never incorporate another file's
    executable or import a proof referring to a different program image.
    """
    if not re.search(rb'(?m)^[ \t]*import\b', data):
        return data
    seen, visiting, imported = set(), set(), []
    remaining = MAX_TEXT - len(data)

    def visit(path, text, root=False):
        nonlocal remaining
        if len(visiting) >= 64:
            raise ValueError('import depth exceeded')
        visiting.add(path)
        local = []
        for line in declarations(text):
            if line.split(None, 1)[0] != b'import':
                local.append(line)
                continue
            match = re.fullmatch(rb'import\s+([A-Za-z_]\w*)', line)
            if not match or local:
                raise ValueError('expected import NAME at start of module')
            child = path.with_name(match[1].decode() + '.form')
            if child in visiting:
                raise ValueError(f'cyclic import: {child.name}')
            if child in seen:
                continue
            if not stat.S_ISREG(child.lstat().st_mode):
                raise ValueError('expected a regular sibling module')
            with child.open('rb') as stream:
                body = stream.read(remaining + 1)
            remaining -= len(body)
            if remaining < 0 or not body or 0 in body:
                raise ValueError('invalid import size or contents')
            visit(child, body)
        visiting.remove(path)
        seen.add(path)
        if not root:
            for line in local:
                if not (re.match(rb'def\s', line) or (re.match(rb'theorem\s', line)
                        and re.search(rb'\bby\s+term\b', line))):
                    raise ValueError('imports must contain only explicit term declarations')
            imported.extend(local)
        return local

    local = visit(source, data, root=True)
    boundary = next((i for i, line in enumerate(local) if line.split(None, 1)[0]
                     in (b'def', b'theorem')), len(local))
    return b'\n'.join(local[:boundary] + imported + local[boundary:])


def parse(data, *, proof_only_allowed=False):
    # Transport the pinned bootstrap sources byte-for-byte.
    if re.fullmatch(rb'[SIWALPMRTF0-9\s]+', data) and data.strip():
        return data, {}
    body, claims, proved = [], {}, {}
    named = False
    for line in declarations(data):
        if not body and not claims and line.split(None, 1)[0] == b'registers':
            named = True
        if named and not claims and line.split(None, 1)[0] not in (b'theorem', b'def'):
            body.append(line)
            continue
        if not claims and re.fullmatch(rb'[SIWALPMRTF0-9 \t]+', line):
            body.append(line)
            continue
        if line.split(None, 1)[0] == b'def' or re.search(rb'\bby\s+term\b', line):
            # Only collect source and display names. parse.form handles tokens,
            # binders, name resolution and the full declaration grammar.
            declaration = re.match(rb'(?:theorem|def)\s+([A-Za-z_]\w*)\s*:', line)
            if not declaration:
                raise ValueError('expected a named term declaration')
            name = declaration[1]
            if name in claims:
                raise ValueError('duplicate theorem name')
            claims[name] = Term(line)
            continue
        logic = re.fullmatch(rb'theorem\s+(\w+)\s*:\s*(.+?)\s+by\s+logic\s+(.+)', line)
        if logic:
            name, statement, proof = logic.groups()
            if name in claims:
                raise ValueError('duplicate theorem name')
            # Discharge imports as explicit implication premises. Earlier
            # obligations must all succeed before the artifact is published.
            dependencies = []
            while proof.startswith(b'use '):
                command, sep, proof = proof.partition(b';')
                dependency = command[4:].strip()
                if not sep or dependency not in proved:
                    raise ValueError('use requires an earlier logical theorem')
                dependencies.append(proved[dependency])
                proof = proof.strip()
            if sum(map(len, dependencies)) + len(statement) > 131072:
                raise ValueError('excessive logical imports')
            prefix = b''.join(b'(' + dep + b') -> ' for dep in dependencies)
            claims[name] = prefix + statement + b'\n' + b'intro;'*len(dependencies) + proof
            proved[name] = statement
            continue
        match = re.fullmatch(rb'theorem\s+(\w+)\s*:.*\s+by\s+affine', line)
        if not match:
            raise ValueError('expected Sys program followed by theorem NAME : outN = SUM by affine')
        name = match[1]
        if name in claims:
            raise ValueError('duplicate theorem name')
        claims[name] = Affine(line)
    if not body and not (proof_only_allowed and claims):
        raise ValueError('missing Form program (use --check for proof modules)')
    return b'\n'.join(body), claims


def frames(claims):
    names = [n for n, claim in claims.items() if isinstance(claim, Term)]
    if names:
        # All definitions and explicit proofs share one ordered native environment.
        yield 'term', [n.decode() for n in names], b'\n'.join(claims[n].source for n in names)
    for name, claim in claims.items():
        if isinstance(claim, bytes):
            yield 'logic', [name.decode()], claim
    for name, claim in claims.items():
        if isinstance(claim, Affine):
            yield 'affine', [name.decode()], claim.source
