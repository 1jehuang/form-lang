"""Form replacement for the Lean `Leaf.Checked` obligation of kernel_artifacts.

Decode an emitted Form ISA image into little-endian 64-bit words, then have
Form check `ak_check` (FormLang/ArchKernelArtifact.form) at exactly those
words: the words decode to the compiled leaf witness, reassemble to
themselves, and every run satisfies the leaf contract. No Lean, no lake.

Only numeric literals and whitelisted leaf names enter the generated proof.
"""
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
FORM_DIR = ROOT / 'FormLang'

# leaf -> (rows, binders, witness, pre, post, total)
LEAVES = {
    'reset': (9, '', 'scrub', 'kl_resetPre', 'kl_resetPost', 'kl_reset_total'),
    'dispatch': (6, '', 'bd_dispatch', 'bd_separated', 'kl_dispatchPost', 'kl_dispatch_total'),
    'invoke': (36, '', 'kgGuest', 'kl_invokePre', 'KgContract', 'kl_invoke_total'),
    'carve': (14, '', 'bcAllocator', 'BcSep', 'kl_carvePost', 'kl_carve_total'),
    'ready': (18, ' (N i : Nat)', 'krScheduleStmt', '(kl_readyPre N i)', '(kl_readyPost N i)',
              '(kl_ready_total N i)'),
}


def numeral(n: int) -> str:
    if n == 0:
        return 'zero'
    bits = bin(n)[3:]
    out = 'one'
    for b in bits:
        out = f'({"akB1" if b == "1" else "akB0"} {out})'
    return out


def obligation(name: str, image: bytes) -> str:
    if name not in LEAVES:
        raise ValueError(f'unknown kernel leaf {name!r}')
    rows, binders, witness, pre, post, total = LEAVES[name]
    if len(image) != rows * 32:
        raise ValueError(f'{name}: expected exactly {rows} Form ISA rows')
    words = [w for w, in struct.iter_unpack('<Q', image)]
    body = 'nil'
    for w in reversed(words):
        body = f'(cons {numeral(w)} {body})'
    return (f'def ak_{name}Words : NList := {body}\n'
            f'theorem ak_{name}_checked{binders} : AkChecked {witness} {pre} {post} ak_{name}Words :=\n'
            f'  ak_check {witness} {pre} {post} {total} ak_{name}Words (eq_refl ak_{name}Words)\n')


def prove(images: dict[str, bytes]) -> None:
    if not images:
        raise ValueError('empty kernel image inventory')
    text = ('import ArchKernelArtifact\n\n'
            'def akB0 : Nat -> Nat := fun (n : Nat) => add n n\n'
            'def akB1 : Nat -> Nat := fun (n : Nat) => succ (add n n)\n')
    text += ''.join(obligation(name, image) for name, image in images.items())
    # The checker resolves imports from the file's own directory.
    fd, path = tempfile.mkstemp(prefix='ZzKernelLeafCheck', suffix='.form', dir=FORM_DIR)
    proof = Path(path)
    try:
        with open(fd, 'w') as f:
            f.write(text)
        result = subprocess.run(['./form', '--check', proof], cwd=ROOT, text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    finally:
        proof.unlink()
    out = result.stdout
    for name in images:
        if result.returncode or f'checked ak_{name}_checked' not in out:
            raise RuntimeError(f'{name}: kernel image contract failed:\n' + out[-2000:])
    rows = sum(len(image) for image in images.values()) // 32
    print(f'PASS: {len(images)} decoded image contracts (Form), {rows} emitted ISA rows')


def main() -> None:
    images = {}
    with tempfile.TemporaryDirectory() as tmp:
        names = [a for a in sys.argv[1:] if a in LEAVES] or list(LEAVES)
        for name in names:
            source = FORM_DIR / f'Kernel{name.capitalize()}.form'
            out = Path(tmp) / f'{name}.bin'
            subprocess.run(['./form', '--kind', 'form', source, out], cwd=ROOT, check=True,
                           stdout=subprocess.DEVNULL)
            images[name] = out.read_bytes()
        if '--mutate' in sys.argv and 'ready' in images:
            # DATA mutant: flip the last row's opcode (jmp 7 -> 6).
            b = bytearray(images['ready'])
            b[-32] ^= 1
            images['ready'] = bytes(b)
        prove(images)


if __name__ == '__main__':
    main()
