"""Generate scoped --check controls beside a scratch copy of FormLang/*.form.

python3 -B scripts/kprint/probes.py ELF SCRATCH_MODULE_DIR
CallerBad and FullBad must fail at caller_ok and k_shared respectively.
The input, admission, single caller and full proof are separate cost probes.
"""
import sys
from pathlib import Path

from gen import emit, nlit, rows_of, slices


def generate(elf, out):
    data = bytearray(elf.read_bytes())
    rows = rows_of(elf)
    spans = slices(data, rows)
    pc = rows[0][1] + 4
    off = 4096 + pc
    if data[off] != 0xe8:
        raise ValueError('expected near call at first print site')
    for suffix in ('', 'Bad'):
        if suffix:
            # Keep the rows fixed and redirect the first call by one byte.
            data[off + 1] ^= 1
        source = emit(data, rows, spans)
        inputs = source.split('theorem k_shared :', 1)[0]
        (out / f'Full{suffix}.form').write_text(source)
        (out / f'Caller{suffix}.form').write_text(inputs + f'''
theorem caller_ok : Holds (optionRec (Option KcInsnN)
  (fun (o : Option (Option KcInsnN)) => Bit) no
  (fun (i : Option KcInsnN) => optionRec KcInsnN (fun (z : Option KcInsnN) => Bit) no knPutsB i)
  (kcDecodeE kSlices kSz {nlit(pc)})) := decide
''')
        if not suffix:
            (out / 'PrintInput.form').write_text(inputs)
            (out / 'Admission.form').write_text(
                'import PrintInput\ntheorem admitted : Holds (kpAdmitN kSlices kSz) := decide\n')


if __name__ == '__main__':
    generate(Path(sys.argv[1]), Path(sys.argv[2]))
