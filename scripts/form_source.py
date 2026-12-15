"""Frame .form proofs for native checking. Only affine claims refer to code."""
import re
import struct


def register(digits):
    if len(digits) > 2 or int(digits) > 26:
        raise ValueError('expected register 0..26')
    return int(digits)


def parse(data, *, proof_only_allowed=False):
    # Transport the pinned bootstrap sources byte-for-byte.
    if re.fullmatch(rb'[SIWALPMRTF0-9\s]+', data) and data.strip():
        return data, {}
    body, claims, proved = [], {}, {}
    for line in data.splitlines():
        line = line.partition(b'#')[0].strip()
        if not line:
            continue
        if not claims and re.fullmatch(rb'[SIWALPMRTF0-9 \t]+', line):
            body.append(line)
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
            induction = re.fullmatch(rb'induction\s+([A-Za-z_]\w*)\s*;\s*(.+)', proof)
            variable = None
            if induction:
                if dependencies:
                    raise ValueError('induction must precede imports in a separate theorem')
                variable, proof = induction.groups()
            claims[name] = logical_frame(prefix + statement, b'intro;'*len(dependencies) + proof,
                                         variable)
            proved[name] = statement
            continue
        match = re.fullmatch(rb'theorem\s+(\w+)\s*:\s*out([0-9]+)\s*=\s*(.+?)\s+by\s+affine', line)
        if not match:
            raise ValueError('expected Sys program followed by theorem NAME : outN = SUM by affine')
        name, dest, expression = match.groups()
        if name in claims:
            raise ValueError('duplicate theorem name')
        terms = []
        for term in expression.split(b'+'):
            term = term.strip()
            if re.fullmatch(rb'in[0-9]+', term):
                terms.append((1, register(term[2:])))
            elif term.isdigit() and len(term) <= 20 and int(term) < 2**64:
                terms.append((0, int(term)))
            else:
                raise ValueError('expected input register or unsigned 64-bit constant')
        claims[name] = (register(dest), terms)
    if not body and not (proof_only_allowed and claims):
        raise ValueError('missing Form program (use --check for proof modules)')
    return b'\n'.join(body), claims


def frames(image, claims):
    for name, claim in claims.items():
        if isinstance(claim, bytes):
            yield 'logic', name.decode(), claim
    affine = {k: v for k, v in claims.items() if not isinstance(v, bytes)}
    if not affine:
        return
    # Only these instructions are affine on the ring of RV64 words.
    if not image or len(image) % 32:
        raise ValueError('missing or incomplete Form instructions')
    for op, d, a, b in struct.iter_unpack('<4Q', image):
        if d > 26 or not ((op == 0 and b == 0) or (op == 1 and max(a, b) <= 26)):
            raise ValueError('affine requires only RV64 register loads (L) and additions (P)')
    for name, (dest, terms) in affine.items():
        header = struct.pack('<3Q', len(image)//32, len(terms), dest)
        yield 'affine', name.decode(), header + image + b''.join(struct.pack('<2Q', *t) for t in terms)


def logical_frame(statement, proof, variable=None):
    """Intern syntax only. The guest derives all goals and checks all scopes."""
    ops = {b'intro': 0, b'split': 1, b'exact': 2, b'apply': 3, b'cases': 4, b'mp': 5}
    steps = []
    for command in proof.split(b';'):
        parts = command.split()
        if not parts or parts[0] not in ops or len(steps) >= 8192:
            raise ValueError('invalid or excessive logic tactics')
        op = ops[parts[0]]
        arity = 0 if op < 2 else 2 if op == 5 else 1
        args = parts[1:]
        if len(args) != arity or any(not a.isdigit() or len(a) > 5 for a in args):
            raise ValueError('invalid tactic arguments')
        steps.append((op, *map(int, args), *([0]*(2-arity))))

    lexemes = re.findall(rb'->|[A-Za-z_]\w*|\S', statement)
    tokens = look = None
    nodes, addresses = [], {}
    base = 524288 + 2 + 3*len(steps)

    def intern(key, record):
        if key not in addresses:
            addresses[key] = base + 3*len(nodes)
            nodes.append(record)
        return addresses[key]

    def connective(tag, left, right):
        node = (tag, left, right)
        return intern(node, node)

    # Holds[X,Y] is conjunction over the concatenation of two ledgers.
    # Nil is true (an identity implication). The head and unit atoms are
    # private keys, distinct from both source identifiers and ledger terms.
    def holds():
        nonlocal look, found
        look = next(tokens, None)
        names = []
        if look != b']':
            while True:
                if not look or not re.fullmatch(rb'[A-Za-z_]\w*', look):
                    raise ValueError('expected ledger name')
                names.append(look)
                look = next(tokens, None)
                if look != b',':
                    break
                look = next(tokens, None)
        if look != b']':
            raise ValueError('expected closing ledger bracket')
        look = next(tokens, None)
        if mode and variable in names:
            found = True
            if names[0] != variable or names.count(variable) != 1:
                raise ValueError('induct on the first ledger only, without repetitions')
            if mode == 'nil':
                names.pop(0)
        if names:
            result = intern(tuple(names), (0, 0, 0))
        else:
            unit = intern(None, (0, 0, 0))
            result = connective(1, unit, unit)
        if mode == 'cons' and names and names[0] == variable:
            result = connective(2, intern(False, (0, 0, 0)), result)
        return result

    def formula(depth=0, precedence=0):
        nonlocal look
        if depth > 128:
            raise ValueError('logic formula too deep')
        token, look = look, next(tokens, None)
        if token == b'(':
            left = formula(depth+1)
            if look != b')':
                raise ValueError('expected closing parenthesis')
            look = next(tokens, None)
        elif token == b'Holds' and look == b'[':
            left = holds()
        elif token and re.fullmatch(rb'[A-Za-z_]\w*', token):
            left = intern(token, (0, 0, 0))
        else:
            raise ValueError('expected proposition')
        while look in (b'->', b'&'):
            tag = 1 if look == b'->' else 2
            if tag < precedence:
                break
            look = next(tokens, None)
            right = formula(depth+1, tag)
            left = connective(tag, left, right)
        return left

    def read(case):
        nonlocal tokens, look, mode
        mode = case
        tokens = iter(lexemes)
        look = next(tokens, None)
        result = formula()
        if look is not None:
            raise ValueError('trailing formula tokens')
        return result

    mode, found = None, False
    root = read(None)
    if variable:
        # Structural induction: establish P([]) and P(t) -> P(h :: t).
        # Both obligations share a native proof stack, not assumptions.
        empty, successor = read('nil'), read('cons')
        if not found:
            raise ValueError('induction variable absent from ledger predicates')
        root = connective(2, empty, connective(1, root, successor))
    return (struct.pack('<2Q', len(steps), root)
            + b''.join(struct.pack('<3Q', *s) for s in steps)
            + b''.join(struct.pack('<3Q', *n) for n in nodes))
