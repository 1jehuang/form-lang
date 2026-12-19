"""Quote linked scanner bytes as data. Native Form checks the entire code and run."""
from concurrent.futures import ThreadPoolExecutor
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


def selector(d):
    # XpsPage contains code, so it must be the root, not a proof-only
    # import. Retain the entire program and proofs through pageEngine.
    # Omit unrelated history, snapshot and Linux receipt specializations
    # and their two imports to stay within the hosted normalization budget.
    # The full unmodified root is checked separately by check.build.
    dependencies(d, 'XpsCases')
    dependencies(d, 'XpsPage')
    source = (d / 'XpsPage.form').read_text()
    imports = 'import XpsImage\nimport XpsBridge\nimport XpsReply\n'
    require(source.startswith(imports), 'unexpected selector imports')
    head, marker, _ = source[len(imports):].partition('\ntheorem pageScan ')
    require(marker and '\ntheorem pageEngine ' in head, 'missing selector proof boundary')
    return 'import XpsImage\n' + head


def receipt(page, data):
    return '\n'.join(['import XpsCases', page, *quote(data),
                      'theorem linked (d : XShift) (law : XDouble d) : SFReceipt raw0 d (XReaches @image d) :=',
                      '  sfLinked raw0 d (XReaches @image d) law (pageEngine d law)',
                      '    (fun (P : SXText -> Prop) (h : P (smImage (XReaches @image d))) => h)', ''])


def native(d, *args):
    return sp.run([ROOT / 'form', *args], cwd=d, env={'PATH': ''},
                  stdout=sp.PIPE, stderr=sp.STDOUT, timeout=180)


def replay(d, frame, names):
    raw = frame.read_bytes()
    require(len(raw) >= 8, 'missing scanner proof frame')
    count, = struct.unpack_from('<Q', raw)
    require(0 < count <= 524288 and len(raw) == 8 + count * 16, 'bad scanner proof frame')
    commits = [(i, op) for i, (op, _) in enumerate(struct.iter_unpack('<QQ', memoryview(raw)[8:]))
               if op in (7, 8)]
    require(len(commits) == len(names) and names[-3:] == [b'checked raw24 by term',
            b'checked raw0 by term', b'checked linked by term'], 'unexpected scanner declarations')
    proofs = sum(op == 8 for _, op in commits)
    # Each control substitutes one same-typed global in the theorem's
    # target. Leave its proof and every other declaration untouched.
    def number(name):
        return names.index(f'checked {name} by term'.encode()) + 1

    def wrong_target(theorem, old, new, uses):
        index, before, after = map(number, (theorem, old, new))
        require(0 < before < index and 0 < after < index and commits[index-1][1] == 8,
                f'bad control for {theorem}')
        start = 8 + (commits[index-2][0] + 1) * 16
        end = 8 + commits[index-1][0] * 16
        refs = [i for i in range(start, end, 16) if struct.unpack_from('<QQ', raw, i) == (2, before)]
        require(len(refs) == uses, f'unexpected {old} references in {theorem}')
        changed = bytearray(raw)
        struct.pack_into('<Q', changed, refs[0]+8, after)
        path = d / f'wrong-{theorem}.frame'
        path.write_bytes(changed)
        return path

    # Drop 24 bytes from the image. Separately, say valid payloads EQUAL
    # the rejection sentinel instead of being strictly smaller than it.
    wrong = wrong_target('linked', 'raw0', 'raw24', 2)
    sentinel = wrong_target('smSafe', 'LtN', 'EqN', 1)
    proc = sp.run(['lean', '--run', 'scripts/TermReplay.lean', frame, wrong, sentinel], cwd=ROOT,
                  capture_output=True, timeout=240)
    expected = (f'ok {len(names)} {proofs}\nreject {len(names)} kernel\n'
                f'reject {number("smSafe")} kernel\n').encode()
    require(proc.returncode == 1 and proc.stdout == expected,
            'independent scanner replay failed: ' + proc.stdout[-240:].decode(errors='replace'))
    return dict(actions=count, declarations=len(names), theorems=proofs,
                wrong_image_rejected=True, false_sentinel_rejected=True)


def verify(d, page, data, reference):
    src = d / 'Scanner.form'
    src.write_text(receipt(page, data))
    # Reproduce the linked leaf from this very root, with the actual
    # register pair, rather than specializing to an unrelated engine.
    obj = d / 'selector.o'
    build = native(d, '--object', 'form_page', '--return', '4,5', '--reference', reference, src, obj)
    require(build.returncode == 0 and obj.read_bytes() == reference.read_bytes(),
            'scanner selector differs: ' + build.stdout[-320:].decode(errors='replace'))
    frame = d / 'scanner.frame'
    proc = native(d, '--proof-frame', src, frame)
    names = proc.stdout.splitlines()[:-1]
    require(proc.returncode == 0 and names == build.stdout.splitlines()[:-1] and
            all(f'checked {name} by term'.encode() in names for name in
                ('sxOverlapsRun', 'sxHeaderRun', 'scExecute', 'smNoFault', 'smRejectOnly',
                 'smSentinelOnly', 'smEmptyOnly', 'smSameWord', 'sxMapRun', 'smRunPost', 'smLinked',
                 'sfSuccess', 'sfEmpty', 'sfReject', 'sfRefuse', 'sfLinked', 'pageEngine', 'linked')),
            'could not check linked scanner: ' + proc.stdout[-320:].decode(errors='replace'))
    return replay(d, frame, names)


def linked_bytes(text, symbols):
    clip = symbols['fk_4_clip']
    start = clip - symbols['efi_main']
    end = start + 1069
    require(0 <= start < end and end+7 < len(text) and
            symbols['fk_5_overlaps'] == clip+21 and symbols['fk_4_mapSummary'] == clip+188 and
            symbols['form_page'] == clip+1076, 'scanner link drift')
    # Exclude seven bytes of padding before form_page. The full text and
    # the object at the leaf symbol are checked by check.build separately.
    return text[start:end]


def check(text, symbols, reference):
    data = linked_bytes(text, symbols)
    with tempfile.TemporaryDirectory(prefix='xps-scanner-', dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
        d = Path(tmp).resolve()
        page = selector(d)
        audit = verify(d, page, data, reference.resolve())
        # Offsets from clip. Exercise each call, both load paths, flag
        # direction, loop displacements, the minimum and the bad return.
        # Only quoted data changes. Never assemble or launch a mutation.
        mutations = (5, 77, 151, 169, 322, 556, 694, 735, 826, 955, 999, 1063)

        def refuse(i):
            altered = bytearray(data)
            altered[i] ^= 1
            src = d / f'Changed{i}.form'
            src.write_text(receipt(page, altered))
            proc = native(d, '--check', src)
            require(proc.returncode == 1 and
                    b'declaration linked failed type checking' in proc.stdout.splitlines(),
                    f'wrong scanner at +{i} accepted or rejected for a different reason')

        with ThreadPoolExecutor(max_workers=3) as pool:
            list(pool.map(refuse, mutations))
        return dict(bytes=len(data), clip=21, overlaps=167, mapSummary=881,
                    corruptions_rejected=len(mutations), lean_replay=audit)
