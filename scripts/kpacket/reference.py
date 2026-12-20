"""Write DIR/<symbol>.{bin,o} KPacket fixture references evaluated in Form.

Replaces the legacy Lean scripts/kpacket/emit.lean. Each route image is the
normal form of kpfBin_* (FormLang/KPacketFixture.form), which kpf_sound_*
proves equal to kaAsm (kpCode ...) for the same channel. Like emit.lean, a
fault control replaces every occurrence of one instruction in the compiled
forward code by another of the same length. Here both instructions are
encoded by Form kaEncB and swapped as aligned 32-byte rows. Each .o is
kpoObj sym img GP (FormLang/KProcessObj.form). Python only converts
numerals to bytes.

usage: python3 -B scripts/kpacket/reference.py DIR GP
"""
import re
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'kadmission'))
from reference import byte_list, bytes_term, copy_sources, numeral_lsb, parse  # noqa: E402

ROOT = Path(__file__).resolve().parents[2]
ROUTES = {'forward_packet': 'kpfBin_forward', 'reverse_packet': 'kpfBin_reverse',
          'small_src': 'kpfBin_smallsrc', 'small_dst': 'kpfBin_smalldst'}


def nat(n: int) -> str:
    return f'(val {numeral_lsb(n)})'


def r(n: int) -> str:
    return nat(n)


# Same pairs as emit.lean, on the forward channel (dst base 3*4096+2593).
MUTANTS = {
    'ignore_send': (f'isub {r(18)} {r(17)} {r(2)}', f'li {r(18)} {nat(0)}'),
    'ignore_receive': (f'isub {r(18)} {r(17)} {r(3)}', f'li {r(18)} {nat(0)}'),
    'ignore_truncation': (f'isub {r(18)} {r(0)} {r(1)}', f'li {r(18)} {nat(0)}'),
    'wrong_owner': (f'li {r(21)} {nat(3 * 4096 + 2593)}', f'li {r(21)} {nat(4096)}'),
    'short_copy': (f'isub {r(0)} {r(0)} {r(17)}', f'li {r(0)} {nat(0)}'),
    'stray_read': (f'isub {r(19)} {r(1)} {r(0)}', f'ldw b1 {r(19)} {r(2)}'),
}


def words(text: str) -> list[int]:
    """(blcons N ... blnil) with N little-endian n0/n1/nz, as in kobj/reference.py."""
    out, bits = [], None
    for tok in re.findall(r'[A-Za-z0-9_]+', text):
        if tok == 'blcons':
            bits = []
        elif tok in ('n0', 'n1'):
            bits.append(tok == 'n1')
        elif tok == 'nz':
            out.append(sum(1 << i for i, b in enumerate(bits) if b))
        elif tok != 'blnil':
            sys.exit(f'unexpected {tok}')
    return out


def unary_list(text: str) -> list[int]:
    out, n = [], None
    for tok in re.findall(r'[A-Za-z0-9_]+', text):
        if tok == 'cons':
            n = 0
        elif tok == 'succ':
            n += 1
        elif tok == 'zero':
            out.append(n)
        elif tok != 'nil':
            sys.exit(f'unexpected {tok}')
    return out


def ev(tmp: str, name: str, body: str, decl: str, ty: str) -> str:
    src = Path(tmp) / f'{name}.form'
    src.write_text(f'import KPacketFixture\nimport KProcessObj\ndef {decl} : {ty} := {body}\n',
                   encoding='ascii')
    res = subprocess.run([str(ROOT / 'form'), '--eval', str(src), decl], capture_output=True, text=True)
    if res.returncode != 0 or not res.stdout.startswith('('):
        sys.exit(f'{name}: {res.stdout}{res.stderr}')
    return res.stdout


def to_bytes(ws: list[int]) -> bytes:
    if any(w >= 1 << 64 for w in ws):
        sys.exit('ISA word exceeds 64 bits')
    return b''.join(w.to_bytes(8, 'little') for w in ws)


def bl_term(data: bytes) -> str:
    ws = [int.from_bytes(data[i:i + 8], 'little') for i in range(0, len(data), 8)]
    return ''.join(f'(blcons {numeral_lsb(w)} ' for w in ws) + 'blnil' + ')' * len(ws)


def main() -> None:
    if len(sys.argv) != 3:
        sys.exit('usage: reference.py DIR GP')
    out, gp = Path(sys.argv[1]), numeral_lsb(int(sys.argv[2]))
    with tempfile.TemporaryDirectory() as tmp:
        copy_sources(tmp)
        with ThreadPoolExecutor(max_workers=6) as pool:
            bins = dict(zip(ROUTES, pool.map(
                lambda s: to_bytes(words(ev(tmp, f'Kx_{s}', ROUTES[s], 'kxB', 'BL'))), ROUTES)))
            rows = list(pool.map(lambda kv: [to_bytes(unary_list(ev(tmp, f'Kx_{kv[0]}_{i}', f'kaEncB ({b})', 'kxR', 'NList')))
                                             for i, b in enumerate(kv[1])], MUTANTS.items()))
            images = {s: (ROUTES[s], b) for s, b in bins.items()}
            fwd = bins['forward_packet']
            for (sym, _), (old, new) in zip(MUTANTS.items(), rows):
                if len(old) != 32 or len(new) != 32 or old == new:
                    sys.exit(f'{sym}: expected distinct one-row encodings')
                hits = [i for i in range(0, len(fwd), 32) if fwd[i:i + 32] == old]
                if not hits:
                    sys.exit(f'{sym}: instruction absent from forward code')
                img = bytearray(fwd)
                for i in hits:
                    img[i:i + 32] = new
                images[sym] = (bl_term(bytes(img)), bytes(img))

            def obj(item):
                sym, (img, _) = item
                body = f'kpoObj {bytes_term(sym.encode())} {img} {gp}'
                head, tail = parse(ev(tmp, f'Ko_{sym}', body, 'kxO', 'BR'))
                if head != 'brok':
                    sys.exit(f'{sym}: object writer failed')
                return sym, byte_list(tail)
            for sym, data in pool.map(obj, images.items()):
                (out / f'{sym}.o').write_bytes(data)
    for sym, (_, data) in images.items():
        (out / f'{sym}.bin').write_bytes(data)


if __name__ == '__main__':
    main()
