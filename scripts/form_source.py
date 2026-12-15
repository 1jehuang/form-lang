"""Frame .form sources and bind affine claims to native compiler output."""
import re
import struct


def register(digits):
    if len(digits) > 2 or int(digits) > 26:
        raise ValueError('expected register 0..26')
    return int(digits)


def parse(data):
    # Transport the pinned bootstrap sources byte-for-byte.
    if re.fullmatch(rb'[SIWALPMRTF0-9\s]+', data) and data.strip():
        return data, {}
    body, claims = [], {}
    for line in data.splitlines():
        line = line.partition(b'#')[0].strip()
        if not line:
            continue
        if not claims and re.fullmatch(rb'[SIWALPMRTF0-9 \t]+', line):
            body.append(line)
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
    if not body:
        raise ValueError('missing Form program')
    return b'\n'.join(body), claims


def frames(image, claims):
    # Only these instructions are affine on the ring of RV64 words.
    if not image or len(image) % 32:
        raise ValueError('missing or incomplete Form instructions')
    for op, d, a, b in struct.iter_unpack('<4Q', image):
        if d > 26 or not ((op == 0 and b == 0) or (op == 1 and max(a, b) <= 26)):
            raise ValueError('affine requires only RV64 register loads (L) and additions (P)')
    for name, (dest, terms) in claims.items():
        header = struct.pack('<3Q', len(image)//32, len(terms), dest)
        yield name.decode(), header + image + b''.join(struct.pack('<2Q', *t) for t in terms)
