"""Untrusted proof producer. The ordinary native Form checker decides acceptance."""
from pathlib import Path
import os
import shutil
import subprocess as sp
import tempfile

from native import HERE, INVALID, require

ROOT = HERE.parents[1]
LO, HI, TOP = 256, 1 << 20, 1 << 34
WIDTH = TOP.bit_length()


def digits(a, b, carry=0):
    """The term contains no assumed sum. Each constructor forces one bit."""
    require(0 <= a <= TOP and 0 <= b <= TOP, 'operand outside XPS page range')
    ops = []
    for _ in range(WIDTH):
        i, j = a & 1, b & 1
        ops.append(f'(xb{i}{j}{carry} ')
        carry = (i + j + carry) >> 1
        a >>= 1
        b >>= 1
    require(not carry, 'unrepresentable page sum')
    return ''.join(ops) + 'XDigits_start' + ')' * WIDTH


def gap(a, b):
    return f'(xGap {digits(a, b - a)})'


def positive(n):
    return f'(@xPositive {bits(n)} {bits(n-1)} {digits(0, n-1, 1)})'


def bits(v):
    require(0 <= v <= TOP, 'number outside XPS page range')
    expr = 'xZ'
    for b in f'{v:0{WIDTH}b}':
        expr = f'({"xE" if b == "0" else "xO"} {expr})'
    return expr


def certificate(rows, word):
    require(rows and len(rows) <= 1024 and 0 <= word < INVALID, 'invalid observation')
    defs, steps, names = [], [], {}

    def name(v):
        if v not in names:
            names[v] = f'v{len(names)}'
            defs.append(f'def {names[v]} : XBits := {bits(v)}')
        return names[v]

    lower, first, total = TOP, 0, 0
    table, proof = 'xNil', 'XProof_nil'
    for i, (k, base, n, attr) in enumerate(reversed(rows)):
        require(k in (0, 7) and attr == 0 and base % 4096 == 0, 'not a normalized Linux interval')
        a = base // 4096
        b = a + n
        A, N, B, L, F, M = map(name, (a, n, b, lower, first, total))
        space = f'(XSpace_make {A} {N} {B} {L} {digits(a,n)} {positive(n)} {gap(b,lower)})'
        steps.append(f'theorem room{i} : XSpace {A} {N} {B} {L} := {space}')
        new = f'rows{i}'
        steps.append(f'def {new} : XTable := xCons {k} {A} {N} {table}')
        args = f'{table} {L} {F} {M}'
        if k == 0 or b <= LO or HI <= a:
            if not k:
                why = f'xReservedProof {A} {B}'
            elif b <= LO:
                why = f'xBelowProof {A} {B} {gap(b,LO)}'
            else:
                why = f'xAboveProof {A} {B} {gap(HI,a)}'
            kind = 'xSeven' if k else 'is_zero'
            step = f'XProof_skip {args} {k} {A} {N} {B} {kind} room{i} ({why}) {proof}'
        else:
            s, t = max(a, LO), min(b, HI)
            delta = t - s
            S, T, D, Z = map(name, (s, t, delta, total+delta))
            lo = f'xFromMin {gap(LO,a)}' if LO <= a else f'xAtMin {gap(a,LO)}'
            hi = f'xToCap {gap(b,HI)}' if b <= HI else f'xAtCap {gap(HI,b)}'
            cut = f'XCutProof_make {A} {B} {S} {T} {D} ({lo}) ({hi}) {digits(s,delta)} {positive(delta)}'
            steps.append(f'theorem cut{i} : XCutProof {A} {B} {S} {T} {D} := {cut}')
            step = f'XProof_take {args} {A} {N} {B} {S} {T} {D} {Z} room{i} cut{i} {digits(delta,total)} {proof}'
            first, total = s, total + delta
        lower = a
        table, proof = new, f'proof{i}'
        steps.append(f'theorem {proof} : XProof {table} {A} {name(first)} {name(total)} := {step}')
    # Re-encode exactly what was supplied, independently of generated names,
    # widths and sums. The kernel must agree on the entire table and result.
    original = 'xNil'
    for k, base, n, _ in reversed(rows):
        original = f'(xCons {k} {bits(base // 4096)} {bits(n)} {original})'
    observed = f'XConfirmed {original} {bits(rows[0][1] // 4096)} {bits(word & 0xffffffff)} {bits(word >> 32)}'
    return '\n'.join(['import XpsSnapshot', *defs, *steps,
                      f'theorem measured : XFact ({observed}) := xReceipt {proof}', ''])


def dependencies(d, stem='XpsSnapshot'):
    path = d / (stem + '.form')
    if not path.exists():
        shutil.copyfile(ROOT / 'FormLang' / path.name, path)
        for line in path.read_text().splitlines():
            if line.startswith('import '):
                dependencies(d, line.split()[1])


def verify(source, reject=None, reference=None):
    # Restrict input lifetime to this private workspace. No original addresses
    # in logs, reports, repository files or error messages. The checker is
    # invoked without Python, an external solver or the Lean toolchain in PATH.
    with tempfile.TemporaryDirectory(prefix='xps-proof-', dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
        d = Path(tmp).resolve()
        path = d / 'Observed.form'
        if reference is None:
            dependencies(d)
            cmd = ['--check', path]
        else:
            # One native job checks pageMeasured and the exact concrete
            # premise it requires. Reassemble the reflected program including
            # the new proof, and compare all object bytes to the reference.
            dependencies(d, 'XpsPage')
            root = (d / 'XpsPage.form').read_text()
            header, body = source.split('\n', 1)
            require(header == 'import XpsSnapshot', 'unexpected snapshot import')
            source = root + '\n' + body
            output = d / 'measured.o'
            cmd = ['--object', 'form_page', '--return', '4,5', '--reference', reference, path, output]
        path.write_text(source)
        run = sp.run([ROOT / 'form', *cmd], cwd=d, env={'PATH': ''},
                     stdout=sp.PIPE, stderr=sp.STDOUT, timeout=45)
        if reference is not None:
            require(run.returncode == 0 and b'checked pageMeasured by term\n' in run.stdout
                    and b'checked pageDelivered by term\n' in run.stdout
                    and output.read_bytes() == reference.read_bytes(), 'measured program or proof differs')
    if reject:
        require(run.returncode == 1 and f'declaration {reject} failed type checking'.encode() in run.stdout,
                'expected rejection at ' + reject)
    else:
        require(run.returncode == 0 and b'checked measured by term' in run.stdout.splitlines(),
                'native Form could not confirm the complete normalized snapshot')


def confirm(rows, word, reference):
    verify(certificate(rows, word), reference=reference)
    verify(certificate(rows, word ^ 1), 'measured')
    verify(certificate(rows, word ^ (1 << 32)), 'measured')
    return dict(ordered_rows=len(rows), result_fields=2, altered_results_rejected=2,
                checked_with_image=True)


def buffer_layout():
    # Native modules resolve siblings only. Stage the exact two input
    # closures together and check the supplied layout, not a duplicate.
    claim = ('import Layout\nimport XpsBuffer\n'
             'theorem checkedLoads : XLayoutFits Descriptor_kind Descriptor_physical '
             'Descriptor_pages Descriptor_attributes Descriptor_size := xLayoutFits\n')
    with tempfile.TemporaryDirectory(prefix='xps-layout-', dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
        d = Path(tmp).resolve()
        dependencies(d, 'XpsBuffer')
        shutil.copyfile(HERE / 'Layout.form', d / 'Layout.form')
        path = d / 'CheckLoads.form'
        for text, expect in [(claim, 0), (claim.replace('Descriptor_pages', 'Descriptor_virtual'), 1)]:
            path.write_text(text)
            p = sp.run([ROOT / 'form', '--check', path], env={'PATH': ''}, cwd=d,
                       stdout=sp.PIPE, stderr=sp.STDOUT, timeout=45)
            msg = b'declaration checkedLoads failed type checking' if expect else b'checked checkedLoads by term'
            require(p.returncode == expect and msg in p.stdout, 'descriptor access proof mismatch')


def public_rows():
    # Below, at, across, and above both cuts. The non-RAM row lies in
    # the middle of the window. The last interval ends exactly at 2^46.
    return [(7, 0, LO-1, 0), (7, (LO-1)*4096, 3, 0), (0, (LO+2)*4096, 1, 0),
            (7, (HI-2)*4096, 3, 0), (7, (TOP-1)*4096, 1, 0)]


def controls():
    buffer_layout()
    good = certificate(public_rows(), (4 << 32) | LO)
    verify(good)
    verify(certificate([(7, 0, TOP, 0)], ((HI-LO) << 32) | LO))
    verify(certificate([(7, 0, LO, 0), (7, HI*4096, 1, 0)], 0))
    # Change only the proposition. A differently typed row, duplicate
    # physical range, or shorter list must not match the very same proof.
    before, claim = good.split('theorem measured : ')
    for original, altered in [('xCons 0 ', 'xCons 7 '),
                              (bits(LO+2), bits(LO+1)),
                              (f'(xCons 7 {bits(TOP-1)} {bits(1)} xNil)', 'xNil')]:
        require(claim.count(original) == 1, 'invalid snapshot rejection control')
        verify(before + 'theorem measured : ' + claim.replace(original, altered), 'measured')
    return dict(valid=3, altered_inputs_rejected=3, checked_loads=4, wrong_field_rejected=True)
