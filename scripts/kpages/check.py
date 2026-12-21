"""Check one explicit paired ELF against the fixed formboot paging proof."""
import argparse
import hashlib
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
ENVELOPES = {
    105836: 'c9686c77f6ff8844ad62f68eeabec4bcf76ed2b3c8dea71ca28472b4039eb2aa',
}

PINNED = ROOT / 'FormLang' / 'KPagesPinned.form'
EXACT = ROOT / 'FormLang' / 'KBootPagesExact.form'
# SHA-256 of the KpPinned spec text that pinned_bytes() mirrors. Any edit to the Form spec
# fails here until this glue is re-reviewed against it.
SPEC_SHA = '188945b8953eaf6dd11f6997f7ee56725a6d22597355cb824ca9b10c714312a2'
SPEC_DEFS = ('def kpPteN', 'def kpNxN', 'def kpCr3N')


def spec_text(text):
    lines = [l for l in text.splitlines() if l.startswith(SPEC_DEFS)]
    return '\n'.join(lines) + '\n' + text[text.index('def kpRootN'):text.index('# Entry value lemmas')]


def nlit(text, name):
    """Value of a binary numeral `def NAME : N := (n1 (n0 ... nz))`, least significant bit first."""
    m = re.search(rf'^def {name} : N := (.*)$', text, re.M)
    toks = re.findall(r'\bn[01]\b|\bnz\b', m.group(1)) if m else []
    if not toks or toks[-1] != 'nz' or 'nz' in toks[:-1]:
        raise ValueError(f'missing N literal {name}')
    v = 0
    for t in reversed(toks[:-1]):
        v = 2 * v + (t == 'n1')
    return v


def closure_text(root):
    """Source of ROOT and its transitive imports, so definitions may move between leaves."""
    seen, todo, parts = set(), [root.stem], []
    while todo:
        name = todo.pop()
        if name in seen:
            continue
        seen.add(name)
        text = (ROOT / 'FormLang' / f'{name}.form').read_text(encoding='utf-8')
        parts.append(text)
        todo += re.findall(r'^import (\S+)$', text, re.M)
    return '\n'.join(parts)


def pinned_bytes():
    """Trusted glue: the byte map KpPinned (FormLang/KPagesPinned.form) requires.

    kp_accept proves KpPinned b -> Holds (KBootPagesExact.accept b). This mirrors KpPinned:
    kpOff t l i = 8192 + (root+l-257)*4096 + 8i holds the little-endian bytes of kpE<l> t i
    for l < 4 and i < 512, and kpOff t 6 1 holds kpCr3N root.
    """
    pinned, exact = PINNED.read_text(encoding='ascii'), closure_text(EXACT)
    if hashlib.sha256(spec_text(pinned).encode()).hexdigest() != SPEC_SHA:
        raise ValueError('KpPinned spec changed; re-review pinned_bytes')
    m = re.search(r'^def slot : Tenant -> Nat := tenantRec \(fun \(x : Tenant\) => Nat\) one two$', exact, re.M)
    if not m or not re.search(r'^def kpRootN : Tenant -> N := tenantRec \(fun \(x : Tenant\) => N\) kb259 kb269$', pinned, re.M):
        raise ValueError('tenant shape changed')
    k = {n: nlit(exact, n) for n in ('kb259', 'kb269', 'kb257', 'kb131', 'kb400083', 'kb600083', 'kb200005', 'kb18000')}
    nx, pte = 1 << 63, lambda r, c: (r + c) * 4096 + 7
    out = {}
    for r, slot in ((k['kb259'], 1), (k['kb269'], 2)):
        levels = ({0: pte(r, 1)}, {0: pte(r, 2)},
                  {0: k['kb131'], 1: pte(r, 3), 2: nx + k['kb400083'], 3: nx + k['kb600083']},
                  {4: nx + pte(r, 5), slot: nx + pte(r, 4), 0: k['kb200005']})
        for l, ents in enumerate(levels):
            for i in range(512):
                off = 8192 + (r + l - k['kb257']) * 4096 + 8 * i
                out.update(zip(range(off, off + 8), ents.get(i, 0).to_bytes(8, 'little')))
        off = 8192 + (r + 6 - k['kb257']) * 4096 + 8
        out.update(zip(range(off, off + 8), (r * 4096).to_bytes(8, 'little')))
    return k['kb18000'], out


def proof_checks(module, theorem):
    """THEOREM in MODULE checks in Form. Production runs this on every call."""
    out = subprocess.run(['./form', '--check', f'FormLang/{module}.form'], cwd=ROOT,
                         capture_output=True, text=True)
    return not out.returncode and f'checked {theorem} by term' in out.stdout


def pinned_proof_checks():
    return proof_checks('KPagesPinned', 'kp_accept')


def probes_proof_checks():
    return proof_checks('KPagesProbes', 'kp_probes')


PINNED_PROOF = pinned_proof_checks  # replaced only by the test entry check_noenv.py
PROBES_PROOF = probes_proof_checks  # likewise
PROBES = ROOT / 'FormLang' / 'KPagesProbes.form'
GEN = ROOT / 'FormLang' / 'KPagesGenSpans.form'


def generated_spans():
    """kgL of FormLang/KPagesGenSpans.form as [(offset, bytes)], or None. kg_pg_accept must
    check; the spans are read with `form --eval` from the same declaration (trusted glue)."""
    if not proof_checks('KPagesGenSpans', 'kg_pg_accept'):
        return None
    out = subprocess.run(['./form', '--eval', 'FormLang/KPagesGenSpans.form', 'kgL'], cwd=ROOT,
                         capture_output=True, text=True)
    if out.returncode:
        return None
    toks = re.findall(r'[()]|[A-Za-z0-9_]+', out.stdout)
    pos = 0

    def take(t):
        nonlocal pos
        if pos >= len(toks) or toks[pos] != t:
            raise ValueError(f'kgL: expected {t}')
        pos += 1

    def num():
        # (n0 x) | (n1 x) | nz, least significant digit outermost
        nonlocal pos
        digits = []
        while toks[pos] == '(':
            pos += 1
            d = toks[pos]
            if d not in ('n0', 'n1'):
                raise ValueError('kgL: numeral')
            digits.append(d == 'n1')
            pos += 1
        take('nz')
        for _ in digits:
            take(')')
        # Encoder bytes may carry leading n0 digits (8-bit terms); only val matters (ksM).
        return sum(1 << i for i, b in enumerate(digits) if b)

    spans = []
    try:
        while toks[pos:pos + 7] == ['(', 'consL', '(', 'Prod', 'N', 'KB', ')']:
            pos += 7
            for t in ('(', 'pair', 'N', 'KB'):
                take(t)
            off, data, depth = num(), bytearray(), 0
            while toks[pos:pos + 2] == ['(', 'kbcons']:
                pos += 2
                v = num()
                if v > 255:
                    raise ValueError('kgL: byte')
                data.append(v)
                depth += 1
            take('kbnil')
            for _ in range(depth + 1):
                take(')')
            spans.append((off, bytes(data)))
        for t in ('(', 'nilL', '(', 'Prod', 'N', 'KB', ')', ')'):
            take(t)
        for _ in spans:
            take(')')
        if pos != len(toks):
            raise ValueError('kgL: trailing output')
    except (ValueError, IndexError):
        return None
    return spans


GEN_SPANS = generated_spans  # replaced only by the test entry check_noenv.py


def check_pinned(image):
    """KpPinned holds of IMAGE, so KBootPagesExact.accept holds by kp_accept."""
    size, want = pinned_bytes()
    if not PINNED_PROOF():
        sys.exit('FAIL: kp_accept does not check')
    if len(image) < size or any(image[o] != v for o, v in want.items()):
        sys.exit('FAIL: page tables differ from KpPinned')


def check_receipt(image):
    """X64ReceiptImage.accept holds of IMAGE (kx_accept_def): length and spans from Form.

    FormLang/KPagesReceiptSpans.form emits kxOut, computed from the same `spans`
    declaration accept uses. Slicing and comparing here is trusted glue.
    """
    with tempfile.NamedTemporaryFile() as empty:
        out = subprocess.run(['./form', '--filter', 'FormLang/KPagesReceiptSpans.form', empty.name],
                             cwd=ROOT, capture_output=True)
    d = out.stdout
    if out.returncode or len(d) < 4:
        sys.exit('FAIL: receipt span filter')
    ok, p = len(image) >= int.from_bytes(d[:4], 'little'), 4
    while p < len(d):
        off, n = int.from_bytes(d[p:p + 4], 'little'), int.from_bytes(d[p + 4:p + 8], 'little')
        if p + 8 + n > len(d):
            sys.exit('FAIL: receipt span filter')
        ok &= image[off:off + n] == d[p + 8:p + 8 + n]
        p += 8 + n
    if not ok:
        sys.exit('FAIL: invalid paired reporting slice')



def check_env(image):
    """The Check.lean envelope checks hold of IMAGE: Guest.Shim/Exit regions, Placement.layout
    and ticks for both tenants, and PairedImage.accept with KBootPages accept (ks_shim, ks_exit,
    ks_env_layout, ks_pi_accept in FormLang/KPagesEnvAccept.form). That module emits ksEnvOut
    from the same ksEnvL that ksEnvAccept checks; slicing and comparing here is trusted glue."""
    with tempfile.NamedTemporaryFile() as empty:
        out = subprocess.run(['./form', '--filter', 'FormLang/KPagesEnvAccept.form', empty.name],
                             cwd=ROOT, capture_output=True)
    if out.returncode:
        sys.exit('FAIL: envelope span filter')
    d, p, bad = out.stdout, 0, []
    while p < len(d):
        off, n = int.from_bytes(d[p:p + 4], 'little'), int.from_bytes(d[p + 4:p + 8], 'little')
        if n == 0 or p + 8 + n > len(d):
            sys.exit('FAIL: envelope span filter')
        bad.append(image[off:off + n] != d[p + 8:p + 8 + n])
        p += 8 + n
    # ksEnvL order: shim, exit (2), layout ta, tb (10), BootPair (4), fixed blocks (14).
    # The split only picks Check.lean's message, in its order; any mismatch rejects.
    if len(bad) != 30:
        sys.exit('FAIL: envelope span filter')
    if any(bad[12:]):
        sys.exit('FAIL: paired dispatcher initialization or executable bytes')
    if any(bad[2:12]):
        sys.exit('FAIL: invalid private job addresses or saved stack')
    if any(bad[:2]):
        sys.exit('FAIL: invalid user shim, output stores or exit interrupt')


def check_generated(image):
    """The generated blocks of PairedImage.accept (dispatch at 0x1640 and the eight other
    PairedProcedures roles) hold of IMAGE: kg_pg_accept in FormLang/KPagesGenSpans.form."""
    spans = GEN_SPANS()
    if spans is None or len(spans) != 9:
        sys.exit('FAIL: generated span list')
    if any(not data or image[off:off + len(data)] != data for off, data in spans):
        sys.exit('FAIL: paired dispatcher initialization or executable bytes')


def check_probes():
    """The walk probes of the retired Check.lean hold: kp_probes (FormLang/KPagesProbes.form)
    proves them for every image with KBootPagesExact.accept, which check_pinned established."""
    if not PROBES_PROOF():
        sys.exit('FAIL: walk probes')


# kpOff t 4 0 for ta and tb: the input page that PairedService.predict reads (259 words).
INPUTS = ((0x8000, 0x8818), (0x12000, 0x12818))


FILTERS = {
    '--predict': 'FormLang/KPagesPredictFilter.form',   # kpPredOut
    '--wire': 'FormLang/KPagesWireFilter.form',         # kwOut
    '--service-wire': 'FormLang/KPagesService.form',    # ksOut
}


def run_filter(module, image):
    """Output of a Form filter over the two input pages, or None if it rejects."""
    with tempfile.NamedTemporaryFile() as f:
        f.write(b''.join(image[a:b] for a, b in INPUTS))
        f.flush()
        out = subprocess.run(['./form', '--filter', module, f.name], cwd=ROOT, capture_output=True)
    return None if out.returncode else out.stdout

def main(skip_envelope=False):
    # skip_envelope is reachable only from the test entry point check_noenv.py.
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('image', type=Path)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--service-wire', action='store_true', help='require the full-gas ingress and sentinel profile')
    mode.add_argument('--wire', action='store_true', help='predict exact private UART transcript')
    mode.add_argument('--predict', action='store_true', help='validate job bounds and emit private expected receipts')
    args = parser.parse_args()
    with args.image.open('rb') as f:
        image = f.read(max(ENVELOPES) + 1)
    if len(image) not in ENVELOPES:
        sys.exit('FAIL: wrong paired ELF size')
    check_pinned(image)
    pinned = bytearray(image)
    for root in (0x4000, 0xe000):
        # 259 input words after the four (KpPinned) table pages.
        pinned[root + 16384:root + 16384 + 2072] = bytes(2072)
    if not skip_envelope and hashlib.sha256(pinned).hexdigest() != ENVELOPES[len(image)]:
        sys.exit('FAIL: unrecognized ELF envelope')
    check_env(image)
    check_generated(image)
    check_probes()
    check_receipt(image)
    flag = ('--service-wire' if args.service_wire else '--wire' if args.wire else
            '--predict' if args.predict else None)
    if flag is None:
        print('PASS: both job CR3s and 4096 paging entries, tokens and nine linked functions')
        return 0
    out = run_filter(FILTERS[flag], image)
    if out is None:
        return 1
    sys.stdout.buffer.write(out)
    return 0

if __name__ == '__main__':
    sys.exit(main())
