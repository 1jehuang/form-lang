"""Build one disposable AN547 image from the Form Kernel's checked boot leaves."""

from hashlib import sha256
from pathlib import Path
import re
import struct
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
ROW = struct.Struct('<4Q')


def command(*args, stdin=None):
    proc = subprocess.run(args, input=stdin, text=True, capture_output=True, timeout=30)
    if proc.returncode:
        raise ValueError(f'{args[0]}: {proc.stderr.strip() or proc.stdout[-300:]}')
    return proc.stdout.splitlines()


def stage(work):
    """Form requires regular sibling imports. Snapshot only the used modules."""
    if any(work.iterdir()):
        raise FileExistsError('expected an empty private build directory')
    pin = (ROOT / 'bootstrap/form.sha256').read_text().split()[0]
    compiler = (ROOT / 'form').read_bytes()
    if sha256(compiler).hexdigest() != pin:
        raise ValueError('form differs from bootstrap/form.sha256')
    (work / 'form').write_bytes(compiler)
    (work / 'form').chmod(0o700)
    pending = ['KernelReset', 'KernelDispatch', 'Execute']
    while pending:
        stem = pending.pop()
        dest = work / f'{stem}.form'
        if dest.exists():
            continue
        base = HERE if stem in ('Thumb', 'Execute') else ROOT / 'FormLang'
        data = (base / dest.name).read_bytes()
        dest.write_bytes(data)
        pending.extend(re.findall(r'^import (\w+)', data.decode(), re.M))


def emit(work, stem, claims):
    source = work / f'{stem}.form'
    output = work / f'{stem}.rows'
    log = command(work / 'form', '--kind', 'form', source, output)
    for claim in claims:
        if log.count(f'checked {claim} by term') != 1:
            raise ValueError(f'{stem}: missing checked {claim}')
    return list(ROW.iter_unpack(output.read_bytes()))


def leaf_evidence(name, source):
    # Erased proofs can be weakened without changing a single output byte.
    # Require the same claims, in the same order, as scripts/kernel/objects.py.
    raw = f'theorem {name}_raw_image (P : ImageFold -> Prop) (h : P {name}Raw) : P @image := h'
    table = f'theorem {name}_image (P : Words -> Prop) (h : P {name}Rows) : P (imageWords @image) := h'
    lines = source.splitlines()
    claims = [f'{name}_raw_image', f'{name}_image']
    if lines.count(raw) != 1 or lines.count(table) != 1 or lines.index(raw) >= lines.index(table):
        raise ValueError(f'{name}: missing or changed row claims')
    if name == 'reset':
        contract = 'theorem reset_contract : ResetContract (imageWords @image) := resetVerified'
        if lines.count('import ResetProof') != 1 or lines.count(contract) != 1 or lines[-1] != contract:
            raise ValueError('missing or changed reset_contract')
        claims.append('reset_contract')
    if source.count('@') != len(claims):
        raise ValueError('unexpected image use')
    return claims, source[source.index(f'def {name}RawRows'):source.index(raw)]


def start(work):
    program = (HERE / 'Start.form.in').read_text()
    library = 'import ImageWords\n'
    for name, count in [('reset', 9), ('dispatch', 6)]:
        stem = 'Kernel' + name.capitalize()
        source = (work / f'{stem}.form').read_text()
        claims, reference = leaf_evidence(name, source)
        rows = emit(work, stem, claims)
        if len(rows) != count:
            raise ValueError(f'{stem}: unexpected row count')
        # Take program words from the checked output, but the reference fold
        # from the leaf's declaration. Form compares them in the joined root.
        library += reference
        words = ' '.join(str(x) for row in rows for x in row)
        program = program.replace('@' + name, f'A {count} {words}')
    (work / 'Leaves.form').write_text(library)
    (work / 'Start.form').write_text(program)
    claim = 'theorem start_raw_image (P : ImageFold -> Prop) (h : P startRaw) : P @image := h'
    if program.splitlines()[-1] != claim or program.count('@') != 1:
        raise ValueError('expected exact startup image claim')
    rows = emit(work, 'Start', ['start_raw_image'])
    if len(rows) != 24:
        raise ValueError('unexpected startup size')
    return rows


def reg(n):
    if n not in (0, 1, 2, 3, 16, 17, 18, 19):
        raise ValueError(f'unmapped register: {n}')
    return f'r{n if n < 4 else n - 12}'


def slot(pc, row):
    """Only the encodings used by Start. Not a general 64-to-32-bit ABI."""
    match row:
        case (0, a, b, 0) if b < 256:
            return f'movs {reg(a)}, #{b}\n nop'
        case (1, a, b, c) if c in (16, 17):
            return f'adds {reg(a)}, {reg(b)}, {reg(c)}\n nop'
        case (2, 18, 18, 16):
            return 'subs r6, r6, r4\n nop'
        case (3, a, b, 0):
            return f'ldr.w {reg(a)}, [r12, {reg(b)}, lsl #2]'
        case (4, a, b, 0):
            return f'str.w {reg(b)}, [r12, {reg(a)}, lsl #2]'
        case (6, a, 0, c) if 2 <= c <= 24 - pc:
            return f'cmp {reg(a)}, #0\n beq.n .Lrow{pc + c}'
        case (7, 0, b, 0) if 1 <= b <= 24 - pc:
            return f'b.n .Lrow{pc + b}\n nop'
        case (7, 1, 4, 0) if pc == 10:
            return 'b.n .Lrow6\n nop'
    raise ValueError(f'unsupported Form row {pc}: {row}')


def assemble(work, rows):
    asm = (HERE / 'entry.s').read_text()
    for pc, row in enumerate(rows):
        asm += f'\n.Lrow{pc}:\n {slot(pc, row)}\n'
    asm += f'.Lrow{len(rows)}:\n bx lr\n nop\n'
    obj = work / 'boot.o'
    raw = work / 'boot.bin'
    command('llvm-mc', '--triple=thumbv8.1m.main-none-eabi', '--mcpu=cortex-m55',
            '--filetype=obj', '-o', obj, stdin=asm)
    command('llvm-objcopy', '-O', 'binary', '--only-section=.text', obj, raw)
    return raw.read_bytes()


# Specialize Execute.form by reduction on the *quoted* bytes. The variables
# here stand for arbitrary input words, scratch registers and previous RAM.
EXECUTION = '''theorem executed_m55 : TContract loaded := tCover loaded
  (fun (r m : TMap) (q p : Nat) => refl TState (tClearPost m q p))
  (fun (r m : TMap) (p : Nat) => refl TState (tFinish m zero p))
  (fun (r m : TMap) (q : Nat) => refl TState (tFinish m (succ q) zero))
  (fun (r m : TMap) (q p : Nat) => refl TState (tFinish m (succ q) (succ p)))
'''


def quote_image(image):
    if len(image) != 180:
        raise ValueError('expected 80 bytes of vectors and caller, 24 slots and return')
    quote = ''.join(f'  mQuote {a} {b} {c} {d} (\n' for a, b, c, d in struct.iter_unpack('4B', image))
    return '\ndef loaded : NList :=\n' + quote + '  nil' + ')' * (len(image) // 4) + '\n'


def check_image(work, rows, image):
    program = (work / 'Start.form').read_text()
    (work / 'Linked.form').write_text('import Execute\n' + program + quote_image(image)
        + 'theorem linked_m55 : Eq NList (mBoard @image) loaded := refl NList loaded\n'
        + EXECUTION
        + 'theorem certified_m55 : TCertificate (mBoard @image) :=\n'
          '  tLinked (mBoard @image) loaded linked_m55 executed_m55\n')
    claims = ['start_raw_image', 'm55_back_edge', 'linked_m55', 'executed_m55', 'certified_m55']
    if emit(work, 'Linked', claims) != rows:
        raise ValueError('startup changed during byte check')


def build(work):
    stage(work)
    rows = start(work)
    image = assemble(work, rows)
    check_image(work, rows, image)
    return image
