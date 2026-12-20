"""Write DIR/<symbol>.bin reference images evaluated in Form.

Replaces the .bin half of the legacy Lean scripts/kprocess/Emit.lean for
clone_arena, store_parent, store_child, send_child and frame_{parent,child,drop}.
Each image is the normal form of a binary instance `k?eBin_*` whose theorem
`k?e_sound_*` (FormLang/K{Clone,Store,Packet,OwnedMap}Emit.form) proves it
equal to kaAsm (compile ...) of the same Lean Emit.lean call. Python only
converts the evaluated little-endian binary numerals to bytes.

usage: python3 -B scripts/kobj/reference.py DIR
"""
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
IMAGES = [
    ('clone_arena', 'KCloneEmit', 'kceBin_clonearena'),
    ('store_parent', 'KStoreEmit', 'kseBin_storeparent'),
    ('store_child', 'KStoreEmit', 'kseBin_storechild'),
    ('send_child', 'KPacketEmit', 'kpeBin_sendchild'),
    ('frame_parent', 'KOwnedMapEmit', 'kmeBin_frameparent'),
    ('frame_child', 'KOwnedMapEmit', 'kmeBin_framechild'),
    ('frame_drop', 'KOwnedMapEmit', 'kmeBin_framedrop'),
]
TOKEN = re.compile(r'\(|\)|[A-Za-z0-9_]+')


def words(text: str) -> list[int]:
    """(blcons N (blcons N ... blnil)) with N little-endian n0/n1/nz."""
    toks = TOKEN.findall(text)
    out, bits, depth = [], None, 0
    for tok in toks:
        if tok == '(':
            continue
        if tok == ')':
            continue
        if tok == 'blcons':
            bits = []
        elif tok in ('n0', 'n1'):
            bits.append(tok == 'n1')
        elif tok == 'nz':
            out.append(sum(1 << i for i, b in enumerate(bits) if b))
            bits = None
        elif tok != 'blnil':
            sys.exit(f'unexpected {tok}')
    return out


def main() -> None:
    if len(sys.argv) != 2:
        sys.exit('usage: reference.py DIR')
    out = Path(sys.argv[1])
    with tempfile.TemporaryDirectory() as tmp:
        for src in (ROOT / 'FormLang').glob('*.form'):
            try:
                shutil.copy(src, tmp)
            except FileNotFoundError:  # other agents' scratch files may vanish
                pass
        for sym, mod, decl in IMAGES:
            r = subprocess.run([str(ROOT / 'form'), '--eval', str(Path(tmp) / f'{mod}.form'), decl],
                               capture_output=True, text=True)
            if r.returncode != 0 or not r.stdout.startswith('('):
                sys.exit(r.stdout + r.stderr)
            data = bytearray()
            for w in words(r.stdout):
                if w >= 1 << 64:
                    sys.exit(f'{sym}: ISA word exceeds 64 bits')
                data += w.to_bytes(8, 'little')
            (out / f'{sym}.bin').write_bytes(bytes(data))


if __name__ == '__main__':
    main()
