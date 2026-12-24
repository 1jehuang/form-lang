"""Generate scoped --check controls beside a scratch copy of FormLang/*.form.

python3 -B scripts/kprint/probes.py ELF SCRATCH_MODULE_DIR
CallerBad and FullBad must fail at caller_ok and k_admission respectively.
Require RejectCall and RejectCallee to pass too. A checker resource limit
on a Bad probe is not evidence that the predicate is false.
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
    callee = data.copy()
    callee[0x18f3] ^= 1
    callee_inputs = emit(callee, rows, spans).split('theorem k_admission :', 1)[0]
    (out / 'RejectCallee.form').write_text(callee_inputs + '''
theorem reject_callee : Holds (notB (kjAdmission kSlices kSz kRows)) := decide
''')
    for suffix in ('', 'Bad'):
        if suffix:
            # Keep the rows fixed and redirect the first call by one byte.
            data[off + 1] ^= 1
        source = emit(data, rows, spans)
        inputs, obligations = source.split('theorem k_admission :', 1)
        if suffix:
            (out / 'RejectCall.form').write_text(inputs + '''
theorem reject_admission : Holds (notB (kjAdmission kSlices kSz kRows)) := decide
theorem reject_body : Holds (notB (kjBody kSlices kSz kRows kjT0 kGroup0)) := decide
''')
        lines = ('theorem k_admission :' + obligations).splitlines()
        for label, line in zip(('Accept', 'Body0', 'Body1', 'Body2', 'Body3'), lines):
            (out / f'{label}{suffix}.form').write_text(inputs + line + '\n')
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
