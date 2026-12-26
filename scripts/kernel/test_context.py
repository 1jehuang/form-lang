"""Retrospective witness: python3 scripts/kernel/test_context.py WORK."""
import re
import sys
import unittest
from pathlib import Path

TOKEN = re.compile(rb'[A-Za-z0-9_]+')
HEADER = re.compile(rb'^(def|inductive|theorem)[ \t]+([A-Za-z0-9_]+)', re.M)


def providers(work):
    binder = (work / 'BindContext.form').read_bytes()
    roots = dict(re.findall(rb'^string (bcxSource\d+) "(\w+)"', binder, re.M))
    visits = re.findall(rb'^word = addr (bcxSource\d+)$', binder, re.M)
    if not roots or set(visits) != roots.keys():
        raise AssertionError('incomplete BindContext roots')
    if not {b'LiveTarget', b'LiveDelivery', b'LiveDrift', b'LiveCharges',
            b'HarborFile', b'VoyageKernel', b'OutletHeard'} <= set(roots.values()):
        raise AssertionError('missing production BindContext provider')
    seen = set()
    original = {}

    def visit(module):
        if module in seen:
            return
        seen.add(module)
        data = (work / (module.decode() + '.form')).read_bytes()
        for dep in re.findall(rb'^import\s+(\w+)', data, re.M):
            visit(dep)
        heads = list(HEADER.finditer(data))
        for i, head in enumerate(heads):
            kind, name = head.groups()
            if kind == b'theorem':
                continue
            if name in original:
                raise AssertionError(f'duplicate provider {name!r}')
            end = heads[i + 1].start() if i + 1 < len(heads) else len(data)
            original[name] = data[head.start():end]

    for key in visits:
        visit(roots[key])
    if not {b'LiveChain', b'LiveSchema', b'LiveBody', b'InLink', b'TickGoal',
            b'LiveFees', b'LiveSpine', b'SpineCertified', b'SpineRun'} <= seen:
        raise AssertionError('missing transitive providers')
    if len(original) <= 2400:
        raise AssertionError('incomplete original declaration set')
    return original


def closure(work, original):
    pending = [body for body in original.values() if body.startswith(b'inductive')]
    for module, theorem in [('LiveReceipt', 'bpConfirm'), ('LiveProof', 'physicalExecution'),
                            ('Resident', 'auditedKernel')]:
        source = (work / f'{module}.form').read_bytes()
        if not re.search(rb'^theorem ' + theorem.encode() + rb'\b', source, re.M):
            raise AssertionError(f'missing surface {theorem}')
        pending.append(source)
    needed = set()
    while pending:
        for token in TOKEN.findall(pending.pop()):
            if token in original and token not in needed:
                needed.add(token)
                pending.append(original[token])
    return needed


def chunks(work):
    link = (work / 'LiveTypes.form').read_bytes()
    match = re.fullmatch(rb'import Environment([1-9]\d*)\n', link)
    if not match:
        raise AssertionError('broken LiveTypes link')
    if len(list(work.glob('Environment*.form'))) != int(match[1]):
        raise AssertionError('unexpected environment pages')
    for i in range(1, int(match[1]) + 1):
        data = (work / f'Environment{i}.form').read_bytes()
        prefix = f'import Environment{i - 1}\n'.encode() if i > 1 else b''
        if not data.startswith(prefix):
            raise AssertionError(f'broken Environment{i} link')
        yield data[len(prefix):]


def validate(original, needed, parts):
    order = {name: i for i, name in enumerate(original)}
    retained = set()
    last = -1
    for data in parts:
        offset = 0
        while offset < len(data):
            head = HEADER.match(data, offset)
            if not head or head[2] not in original:
                raise AssertionError(f'foreign declaration at {data[offset:offset + 48]!r}')
            name = head[2]
            if order[name] <= last:
                raise AssertionError(f'out of order: {name!r}')
            # Binder appends one LF beyond the complete raw provider span.
            raw = original[name] + b'\n'
            if not data.startswith(raw, offset):
                raise AssertionError(f'changed declaration: {name!r}')
            offset += len(raw)
            last = order[name]
            retained.add(name)
    missing = needed - retained
    if missing:
        raise AssertionError(f'missing dependencies: {sorted(missing)[:8]}')
    if len(original) - len(retained) < 100:
        raise AssertionError('fewer than 100 definitions sliced')
    return retained


@unittest.skipUnless(__name__ == '__main__', 'requires WORK')
class Context(unittest.TestCase):
    def test_projection(self):
        original = providers(work)
        needed = closure(work, original)
        parts = list(chunks(work))
        kept = validate(original, needed, parts)
        print(f'{len(needed)} needed, {len(kept)} retained, {len(original) - len(kept)} sliced')
        names = [n for n in original if n in needed and original[n].startswith(b'def')]
        a, b = (original[n] + b'\n' for n in names[:2])
        data = b''.join(parts)
        for reason, mutant in [
            ('missing dependencies', data.replace(a, b'', 1)),
            ('changed declaration', data.replace(a, a.replace(b'def ', b'def  ', 1), 1)),
            ('out of order', b + data.replace(b, b'', 1)),
            ('foreign declaration', data + b'def ForeignContextWitness : Type := Nat\n\n'),
        ]:
            with self.subTest(reason=reason), self.assertRaisesRegex(AssertionError, reason):
                validate(original, needed, [mutant])
        self.assertEqual(validate(original, needed, parts), kept)


if __name__ == '__main__':
    work = Path(sys.argv.pop(1))
    unittest.main()
