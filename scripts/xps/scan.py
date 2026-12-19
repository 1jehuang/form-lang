"""Quote linked scanner bytes as data. Native Form checks the entire code and run."""
from pathlib import Path
import os
import struct
import subprocess as sp
import tempfile

from native import require
from snapshot import dependencies, ROOT


def quote(data):
    # Independent decimal literals. Never use the machine's sxNN constants,
    # read a disassembler's mnemonics or drop unknown bytes or padding.
    lines = [f'def octet{b} : Count := {b}' for b in sorted(set(data))]
    tail = 'sxNil'
    for i in reversed(range(0, len(data), 24)):
        expr = tail
        for b in reversed(data[i:i+24]):
            expr = f'(sxByte octet{b} {expr})'
        tail = f'raw{i}'
        lines.append(f'def {tail} : SXText := {expr}')
    return lines


def receipt(data):
    return '\n'.join(['import XpsOverlap', *quote(data),
                      'theorem linked : SOChecked raw0 := soLinked raw0 '
                      '(fun (P : SXText -> Prop) (h : P (sxImage sxOverlaps)) => h)', ''])


def verify(d, data, refuse=False):
    src = d / 'Scanner.form'
    src.write_text(receipt(data))
    frame = d / 'scanner.frame'
    args = ['--check', src] if refuse else ['--proof-frame', src, frame]
    proc = sp.run([ROOT / 'form', *args], cwd=d, env={'PATH': ''},
                  stdout=sp.PIPE, stderr=sp.STDOUT, timeout=150)
    if refuse:
        require(proc.returncode == 1 and b'declaration linked failed type checking' in proc.stdout.splitlines(),
                'wrong scanner accepted or rejected for a different reason')
        return
    names = proc.stdout.splitlines()[:-1]
    require(proc.returncode == 0 and names[-1:] == [b'checked linked by term'],
            'could not check linked scanner: ' + proc.stdout[-320:].decode(errors='replace'))
    raw = frame.read_bytes()
    count, = struct.unpack_from('<Q', raw)
    require(0 < count <= 524288 and len(raw) == 8 + count * 16, 'bad scanner proof frame')
    proofs = sum(op == 8 for op, arg in struct.iter_unpack('<QQ', memoryview(raw)[8:]))
    replay = sp.run(['lean', '--run', 'scripts/TermReplay.lean', frame], cwd=ROOT,
                    capture_output=True, timeout=240)
    require(replay.returncode == 0 and replay.stdout == f'ok {len(names)} {proofs}\n'.encode(),
            'independent scanner replay failed: ' + replay.stdout[-180:].decode(errors='replace'))
    return dict(actions=count, declarations=len(names), theorems=proofs)


def check(text, symbols):
    start = symbols['fk_5_overlaps'] - symbols['efi_main']
    end = symbols['fk_4_mapSummary'] - symbols['efi_main']
    require(0 <= start < end <= len(text) and end - start == 167 and
            symbols['fk_5_overlaps'] == symbols['fk_4_clip'] + 21, 'overlap link drift')
    data = text[start:end]
    with tempfile.TemporaryDirectory(prefix='xps-scanner-', dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
        d = Path(tmp).resolve()
        dependencies(d, 'XpsOverlap')
        audit = verify(d, data)
        # Read offset, strict JA and short loop displacement. These are
        # quoted data only. Neither a mutation nor a probe is launched here.
        mutations = (0x38, 0x82, 0x94)
        for i in mutations:
            altered = bytearray(data)
            altered[i] ^= 1
            verify(d, altered, refuse=True)
        return dict(bytes=len(data), corruptions_rejected=len(mutations), lean_replay=audit)
