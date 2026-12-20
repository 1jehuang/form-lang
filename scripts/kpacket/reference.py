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

import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from form_reference import bl_term, copy_sources, ev, nat, obj, row, swap_rows, to_bytes, words  # noqa: E402

IMPORTS = ('KPacketFixture', 'KProcessObj')
ROUTES = {'forward_packet': 'kpfBin_forward', 'reverse_packet': 'kpfBin_reverse',
          'small_src': 'kpfBin_smallsrc', 'small_dst': 'kpfBin_smalldst'}
r = nat
# Same pairs as emit.lean, on the forward channel (dst base 3*4096+2593).
MUTANTS = {
    'ignore_send': (f'isub {r(18)} {r(17)} {r(2)}', f'li {r(18)} {nat(0)}'),
    'ignore_receive': (f'isub {r(18)} {r(17)} {r(3)}', f'li {r(18)} {nat(0)}'),
    'ignore_truncation': (f'isub {r(18)} {r(0)} {r(1)}', f'li {r(18)} {nat(0)}'),
    'wrong_owner': (f'li {r(21)} {nat(3 * 4096 + 2593)}', f'li {r(21)} {nat(4096)}'),
    'short_copy': (f'isub {r(0)} {r(0)} {r(17)}', f'li {r(0)} {nat(0)}'),
    'stray_read': (f'isub {r(19)} {r(1)} {r(0)}', f'ldw b1 {r(19)} {r(2)}'),
}


def main() -> None:
    if len(sys.argv) != 3:
        sys.exit('usage: reference.py DIR GP')
    out, gp = Path(sys.argv[1]), int(sys.argv[2])
    with tempfile.TemporaryDirectory() as tmp, ThreadPoolExecutor(max_workers=6) as pool:
        copy_sources(tmp)
        images = dict(zip(ROUTES, pool.map(
            lambda s: (ROUTES[s], to_bytes(words(ev(tmp, IMPORTS, f'Kx_{s}', ROUTES[s], 'BL')))), ROUTES)))
        fwd = images['forward_packet'][1]
        rows = pool.map(lambda kv: [row(tmp, IMPORTS, f'Kr_{kv[0]}_{i}', b) for i, b in enumerate(kv[1])],
                        MUTANTS.items())
        for sym, (old, new) in zip(MUTANTS, rows):
            img = swap_rows(fwd, old, new, sym)
            images[sym] = (bl_term(img), img)
        objs = pool.map(lambda kv: obj(tmp, IMPORTS, kv[0], kv[1][0], gp), images.items())
        for (sym, (_, data)), o in zip(images.items(), objs):
            (out / f'{sym}.bin').write_bytes(data)
            (out / f'{sym}.o').write_bytes(o)


if __name__ == '__main__':
    main()
