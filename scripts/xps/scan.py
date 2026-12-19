"""Quote linked scanner bytes as data. Native Form checks the entire code and run."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import os
import struct
import subprocess as sp
import tempfile

from native import require
from snapshot import dependencies, ROOT


def quote(data, prefix='raw'):
    # Independent decimal literals. Never use the machine's sxNN constants,
    # read a disassembler's mnemonics or drop unknown bytes or padding.
    byte = prefix + 'Octet'
    lines = [f'def {byte}{b} : Count := {b}' for b in sorted(set(data))]
    tail = 'sxNil'
    for i in reversed(range(0, len(data), 24)):
        expr = tail
        for b in reversed(data[i:i+24]):
            expr = f'(sxByte {byte}{b} {expr})'
        tail = f'{prefix}{i}'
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


def count_frame(frame, names, last='linked'):
    raw = frame.read_bytes()
    require(len(raw) >= 8, 'missing native proof frame')
    count, = struct.unpack_from('<Q', raw)
    require(0 < count <= 524288 and len(raw) == 8 + count * 16, 'bad native proof frame')
    commits = [op for op, _ in struct.iter_unpack('<QQ', memoryview(raw)[8:]) if op in (7, 8)]
    require(len(commits) == len(names) and names[-1:] == [f'checked {last} by term'.encode()]
            and commits[-1:] == [8], 'unexpected last proof declaration')
    return dict(actions=count, declarations=len(names), theorems=commits.count(8))


def reject(d, src, name):
    proc = native(d, '--check', src)
    require(proc.returncode == 1 and
            f'declaration {name} failed type checking'.encode() in proc.stdout.splitlines(),
            f'{src.stem} accepted or rejected for a different reason than {name}')


def chain(page, data, leaf):
    # Instantiate the x86 selector and scanner together with the very same
    # reflected @image that the independent concrete cases below compile.
    return '\n'.join(['import XpsScanCall', page, *quote(leaf, 'page'), *quote(data), '''theorem linkedScanner (d : XShift) (law : XDouble d) : XCScanner raw0 page0 d (XReaches @image d) :=
  xcScanner raw0 page0 d (XReaches @image d) law (pageEngine d law)
    (fun (k r a p s n : Count) (P : Prop -> Prop)
      (h : P (forall (post : Count -> Count -> Prop), XLForm d xlPlain k r a p post -> post s n)) => h)
    (fun (P : SXText -> Prop) (h : P (smImage (XReaches @image d))) => h)
    (fun (P : SXText -> Prop) (h : P xlImage) => h)
theorem linked (d : XShift) (law : XDouble d) : XAScanner d (xaMap d (XReaches @image d)) :=
  xaCallMap (linkedScanner d law)
'''])


def check_chain(d, page, data, leaf):
    dependencies(d, 'XpsScanCall')
    src, frame = d / 'Chain.form', d / 'chain.frame'
    src.write_text(chain(page, data, leaf))
    proc = native(d, '--proof-frame', src, frame)
    names = proc.stdout.splitlines()[:-1]
    require(proc.returncode == 0 and all(f'checked {n} by term'.encode() in names for n in
            ('xlReduce', 'xlJump', 'xlGuard', 'xlErase', 'xlEquivalent', 'xlNative', 'xlLinked',
             'scExecute', 'smLinked', 'xcScanner', 'xcRun', 'xaCallMap', 'pageEngine', 'linkedScanner', 'linked')),
            'x86 selector and scanner proof failed: ' + proc.stdout[-240:].decode(errors='replace'))
    return count_frame(frame, names)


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
    # Same-typed substitutions. Confirm both fail inside the kernel, not
    # in parsing, linking, or the later object comparison.
    wrong = d / 'Short.form'
    wrong.write_text(src.read_text().replace('SFReceipt raw0', 'SFReceipt raw24'))
    reject(d, wrong, 'linked')
    private = d / 'false'
    private.mkdir()
    dependencies(private, 'XpsExact')
    exact = private / 'XpsExact.form'
    before = 'LtN (xPayload (xBase32 d) x n) (sxMaximum d) :='
    body = exact.read_text()
    require(body.count(before) == 1, 'missing safe result bound')
    exact.write_text(body.replace(before, before.replace('LtN', 'EqN')))
    reject(private, exact, 'smSafe')
    return dict(count_frame(frame, names), wrong_image_rejected=True, false_sentinel_rejected=True)


def linked_bytes(text, symbols):
    clip = symbols['fk_4_clip']
    start = clip - symbols['efi_main']
    end = start + 1069
    require(0 <= start < end and end+7 < len(text) and
            symbols['fk_5_overlaps'] == clip+21 and symbols['fk_4_mapSummary'] == clip+188 and
            symbols['form_page'] == clip+1076, 'scanner link drift')
    require(text[end:end+7] == b'\xcc' * 7 and end + 7 + 243 <= len(text), 'bad selector boundary')
    return text[start:end]


def check(text, symbols, reference):
    data = linked_bytes(text, symbols)
    with tempfile.TemporaryDirectory(prefix='xps-scanner-', dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
        d = Path(tmp).resolve()
        page = selector(d)
        audit = verify(d, page, data, reference.resolve())
        offset = symbols['form_page'] - symbols['efi_main']
        leaf = text[offset:offset+243]
        joined = check_chain(d, page, data, leaf)
        # Offsets from clip. Exercise each call, both load paths, flag
        # direction, loop displacements, the minimum and the bad return.
        # Only quoted data changes. Never assemble or launch a mutation.
        mutations = (5, 77, 151, 169, 322, 556, 694, 735, 826, 955, 999, 1063)

        # Exercise LEA, CMOVB, JZ and the register pair at return.
        selectors = (47, 75, 197, 229)

        def refuse(i):
            altered = bytearray(data + leaf)
            altered[i] ^= 1
            src = d / f'Changed{i}.form'
            if i < len(data):
                src.write_text(receipt(page, altered[:len(data)]))
            else:
                src.write_text(chain(page, data, altered[len(data):]))
            # The chain introduces the two byte equalities at linkedScanner.
            # Its final linked theorem only eliminates that checked port.
            reject(d, src, 'linked' if i < len(data) else 'linkedScanner')

        with ThreadPoolExecutor(max_workers=3) as pool:
            list(pool.map(refuse, (*mutations, *(len(data) + i for i in selectors))))
        return dict(bytes=len(data), clip=21, overlaps=167, mapSummary=881, selector=len(leaf),
                    corruptions_rejected=len(mutations), selector_corruptions_rejected=len(selectors),
                    native_cases=audit, native_chain=joined)
