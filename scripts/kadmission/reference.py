"""Write DIR/kadmission_<t>_<b>_<op>.{bin,o} references evaluated in Form.

The .o files are `kaObjB` from FormLang/KAdmissionObj.form (OPEN: no Form
theorem yet ties that writer to X64 lowerA; the gate cross-checks it
against the independent objects.py producer).

Replaces the legacy Lean emit.lean. Each image is the normal form of
`kaImgB t b op` from FormLang/KAdmissionEmit.form, which `kaEmit_sound`
proves equal to `kaAsm (compile (transition t b op))`, the Form port of
Encode.assemble applied to the KAdmission transition. Python only converts
the evaluated little-endian binary numerals to bytes.
"""
import re
import shutil
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
TENANTS = 65536
OPS = ('reserve', 'dispatch', 'finish')
FORM_OPS = ('kreserve', 'kdispatch', 'kfinish')


def fail(message: str) -> None:
    sys.exit(message)


def tenant_id(text: str) -> int:
    if not text.isascii() or not text.isdecimal():
        fail('invalid tenant')
    if int(text) >= TENANTS:
        fail('tenant out of range')
    return int(text)


def numeral_lsb(n: int) -> str:
    if n == 0:
        return 'nz'
    return f'(n{n & 1} {numeral_lsb(n >> 1)})'


TOKEN = re.compile(r'\(|\)|[A-Za-z0-9_]+')


def parse(text: str):
    # Iterative: object byte lists nest thousands deep.
    stack: list[list] = [[]]
    for tok in TOKEN.findall(text):
        if tok == '(':
            stack.append([])
        elif tok == ')':
            if len(stack) < 2:
                fail('unbalanced output from form --eval')
            done = stack.pop()
            stack[-1].append(done)
        else:
            stack[-1].append(tok)
    if len(stack) != 1 or len(stack[0]) != 1:
        fail('trailing output from form --eval')
    return stack[0][0]


def nat(term) -> int:
    if term == 'nz':
        return 0
    head, rest = term
    if head not in ('n0', 'n1'):
        fail(f'unexpected numeral {head}')
    return 2 * nat(rest) + (head == 'n1')


def words(term) -> list[int]:
    out = []
    while term != 'blnil':
        head, w, term = term
        if head != 'blcons':
            fail(f'unexpected list constructor {head}')
        out.append(nat(w))
    return out


def lists(term) -> list[list[int]]:
    out = []
    while term != 'bllnil':
        head, l, term = term
        if head != 'bllcons':
            fail(f'unexpected list constructor {head}')
        out.append(words(l))
    return out


def main() -> None:
    if len(sys.argv) < 3:
        fail('expected output directory and tenant IDs')
    out = Path(sys.argv[1])
    tenants = list(dict.fromkeys(tenant_id(t) for t in sys.argv[2:]))
    cases = [(t, b, i) for t in tenants for b in (0, 1) for i in range(3)]
    body = 'bllnil'
    for t, b, i in reversed(cases):
        bit = 'yes' if b else 'no'
        body = f'(bllcons (kaImgB {numeral_lsb(t)} {bit} {FORM_OPS[i]}) {body})'
    with tempfile.TemporaryDirectory() as tmp:
        copy_sources(tmp)
        module = Path(tmp) / 'KAdmissionReference.form'
        module.write_text('import KAdmissionEmit\n'
                          'def BLL : Type := %type\n'
                          'def bllnil : BLL := %ctor\n'
                          'def bllcons : BL -> BLL -> BLL := %ctor\n'
                          f'def kaReference : BLL := {body}\n', encoding='ascii')
        res = subprocess.run([str(ROOT / 'form'), '--eval', str(module), 'kaReference'],
                             capture_output=True, text=True)
    if res.returncode != 0 or not res.stdout.startswith('('):
        fail(res.stdout + res.stderr)
    images = lists(parse(res.stdout))
    if len(images) != len(cases):
        fail('wrong number of images')
    for (t, b, i), image in zip(cases, images):
        data = bytearray()
        for w in image:
            if w >= 1 << 64:
                fail('ISA word out of range')
            data += w.to_bytes(8, 'little')
        (out / f'kadmission_{t}_{b}_{OPS[i]}.bin').write_bytes(bytes(data))
    with ThreadPoolExecutor(max_workers=6) as pool:
        for name, data in pool.map(lambda c: obj(*c), cases):
            (out / f'{name}.o').write_bytes(data)


def copy_sources(tmp: str) -> None:
    # Other agents' scratch files may vanish between glob and copy.
    for src in (ROOT / 'FormLang').glob('*.form'):
        try:
            shutil.copy(src, tmp)
        except FileNotFoundError:
            pass


def bytes_term(data: bytes) -> str:
    body = 'bsnil'
    for x in reversed(data):
        body = f'(bscons {numeral_lsb(x)} {body})'
    return body


def byte_list(term) -> bytes:
    out = bytearray()
    while term != 'bsnil':
        head, x, term = term
        if head != 'bscons':
            fail(f'unexpected byte constructor {head}')
        if nat(x) > 255:
            fail('byte out of range')
        out.append(nat(x))
    return bytes(out)


def obj(t: int, b: int, i: int) -> tuple[str, bytes]:
    """The relocatable object `kaObjB sym t b op` (KAdmissionObj.form)."""
    name = f'kadmission_{t}_{b}_{OPS[i]}'
    bit = 'yes' if b else 'no'
    with tempfile.TemporaryDirectory() as tmp:
        copy_sources(tmp)
        module = Path(tmp) / 'KAdmissionObject.form'
        module.write_text('import KAdmissionObj\n'
                          f'def kaObject : BR := kaObjB {bytes_term(name.encode())} '
                          f'{numeral_lsb(t)} {bit} {FORM_OPS[i]}\n', encoding='ascii')
        res = subprocess.run([str(ROOT / 'form'), '--eval', str(module), 'kaObject'],
                             capture_output=True, text=True)
    if res.returncode != 0 or not res.stdout.startswith('('):
        fail(res.stdout + res.stderr)
    head, body = parse(res.stdout)
    if head != 'brok':
        fail(f'{name}: object writer failed')
    return name, byte_list(body)


if __name__ == '__main__':
    main()
