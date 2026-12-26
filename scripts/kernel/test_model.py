"""Exercise the post-extraction image gates, not ELF or ledger authentication."""
import os
import re
from pathlib import Path
import subprocess
import tempfile
from time import monotonic

SCRIPTS = Path(__file__).resolve().parent
ROOT = SCRIPTS.parents[1]
# movabs rcx, imm64; call raw ret; raw ud2 (entry); raw ret
TEXT = bytes.fromhex('48b9 7856341290785634 e802000000 0f0b c3')
DUMP = TEXT.hex(' ') + '\n'
RAW = '40100f - Z - 0 @raw 0 0f0b\n401011 - t - 0 @raw 1 c3\n'
PLAN = RAW + '401000 c i 3456789012345678 0 sample 0\n40100a C c 401011 0 sample 1\n'
HEADER = f"TEXT 401000 {len(TEXT):x} 40100f {'a'*64} {'b'*64}\n"


def exercise(d, form):
    for module in (ROOT / 'FormLang').glob('*.form'):
        (d / module.name).write_bytes(module.read_bytes())

    def run(*args, data='', reject=None):
        start = monotonic()
        p = subprocess.run(args, cwd=d, text=True, input=data, capture_output=True,
                           env=dict(os.environ, LC_ALL='C'))
        log = p.stdout + p.stderr
        if reject and any(word in log.lower() for word in ("budget exhausted", "budget exceeded")):
            raise AssertionError(log[-800:])
        if (p.returncode != 0 if not reject else p.returncode <= 0 or reject not in log):
            raise AssertionError((args, reject, p.returncode, log[-800:]))
        if args[0] == form:
            print(f'{reject or "accepted"}: {monotonic()-start:.3f}s')
        return p.stdout

    def awk(name, data, *files, reject=None):
        return run('awk', '-f', SCRIPTS / (name + '.awk'), *files, data=data, reject=reject)

    def model(plan, reject=None):
        return awk('Model', HEADER + plan + 'BYTES\n' + DUMP, reject=reject)

    image = model(PLAN)
    if image.splitlines()[1:] != [
        'text 401000 18 2 4',
        'site 0 401000 c i 3456789012345678 0 48b97856341290785634 sample 0',
        'site 1 40100a C c 3 0 e802000000 sample 1',
        'site 2 40100f - Z 0 0 0f0b @raw 0',
        'site 3 401011 - t 0 0 c3 @raw 1',
    ]:
        raise AssertionError(image)
    model(PLAN + RAW, 'duplicate instruction')
    model(PLAN.replace(RAW, ''), 'no entry point')
    model(PLAN.replace('0f0b', '0f05'), 'raw bytes disagree')
    model(PLAN.replace('C c 401011', 'C c 401001'), 'non-instruction target')
    awk('Operands', image)
    awk('Operands', image.replace('3456789012345678', '3456789012345679'),
        reject='operand mismatch')
    awk('Operands', image.replace('C c 3', 'C c 2'), reject='wrong target')

    def quote(content, dump, ledger, reject=None, adapter=SCRIPTS / 'QuoteModel.awk'):
        (d / 'image').write_text(content)
        (d / 'ledger').write_text(ledger)
        run('awk', '-v', f'recipes={ROOT / "bootstrap/host.txt"}', '-v', 'ledger=ledger',
            '-f', SCRIPTS / 'Recipes.awk', '-f', adapter,
            'image', '-', data=dump, reject=reject)

    def check(reject=None):
        inventory = awk('Coverage', '', 'pages', 'image').splitlines()
        units = (d / 'units').read_text().splitlines()
        if not units or (reject and len(units) != 1):
            raise AssertionError(units)
        log = ''.join(run(form, '--check', unit, reject=reject) for unit in units)
        if not reject:
            seen = re.findall(r'^checked (im[A-Za-z]+[0-9]+) by term$', log, re.M)
            if seen != inventory:
                raise AssertionError((seen[-5:], inventory[-5:]))
        return inventory

    page = 'BoundPage0.form'
    work = 'work sample\n'
    def row(i, ops):
        return f'row {i} instructions={len(ops)} ops={ops} effects=-\n'

    def fixture(rows):
        text = b''
        lines = []
        ledger = work
        for i, sites in enumerate(rows):
            ledger += row(i, ''.join(site[0] for site in sites))
            for site in sites:
                lines.append(f'site {len(lines)} {0x401000+len(text):x} {site} sample {i}\n')
                text += bytes.fromhex(site.split()[-1])
        layout = f'text 401000 {len(text)} 0 {len(lines)}\n'
        content = image.splitlines()[0] + '\n' + layout + ''.join(lines)
        awk('Operands', content)
        return content, text.hex(' ') + '\n', ledger

    def alu(op, imm='c i 0 8 48c7c100000000'):
        return ['k r 8 8 488b45f8', imm, op, 'm w 8 8 488945f8']

    add = alu('A i 0 8 4801c8')
    both = fixture([add, alu('B i 0 8 4821c8')])
    content, dump, ledger = both
    quote(content.replace('site 1 ', 'site 0 '), dump, ledger, 'invalid site')
    quote(content.rsplit('site 7', 1)[0], dump, ledger, 'extra byte')
    quote(content, dump, work, 'missing or repeated work row')
    quote(content, dump, ledger + row(0, 'kcAm'), 'bad work row')
    quote(image, DUMP, work + row(0, 'c') + row(1, 'C'), 'no derivation for c')
    quote(*both)
    check()
    # Only the source recipe changes. ADD and AND have identical charge.
    quote(content, dump, ledger.replace('kcAm', 'kcBm'))
    check('declaration imMatch0 failed type checking')
    quote(*both)

    def reject_edits(*edits):
        path = d / page
        source = path.read_text()
        for old, new in edits:
            if source.count(old) != 1:
                raise AssertionError(old)
            path.write_text(source.replace(old, new))
            check("declaration imBytes0 failed type checking")
        path.write_text(source)
        check()

    reject_edits(('ioAi (se_A', 'ioBi (se_B'))
    quote(*fixture([add]))
    check()
    reject_edits(('se_cImm ib08 ib00', 'se_cImm ib08 ib01'))
    jump = ['H j 0 8 ebfe']
    quote(*fixture([jump]))
    check()
    reject_edits(('se_HShort ib08 ibfe', 'se_HShort ib08 ibff'))
    # The operand stream is an input to synthesis, not the bytes already
    # proved by imBytes. A stale displacement or width breaks production.
    path = d / page
    source = path.read_text()
    field = 'lcByte ib08 ibfe'
    if source.count(field) != 1:
        raise AssertionError(source[:650])
    for stale in ('lcByte ib08 ibff', 'lcBare ib08'):
        path.write_text(source.replace(field, stale))
        check('declaration imProduce0 failed type checking')
    path.write_text(source)

    # Change the image alone, leaving the separately quoted section intact.
    # Keep the mismatch small: budget exhaustion is not a type rejection.
    tiny = HEADER.replace('12 40100f', '1 401000') + '401000 - t - 0 @raw 0 c3\nBYTES\nc3\n'
    quote(awk('Model', tiny), 'c3\n', '')
    check()
    # Same tiny return, but with an execution proof for the wrong context.
    path = d / page
    source = path.read_text()
    changed = source.replace('(imRun0 b l r)', '(imRun0 b r l)')
    if changed == source:
        raise AssertionError('missing execution receipt')
    path.write_text(changed)
    check('declaration imAccount0 failed type checking')
    # A syntactically valid claim on an empty tape is not a receipt for
    # the raw return, and vice versa. Require the named proof to fail.
    for theorem in ('Direct', 'Visible'):
        header = f': Sg{theorem} imPage0 imPlan0'
        if source.count(header) != 1:
            raise AssertionError(header)
        path.write_text(source.replace(header, f': Sg{theorem} imPage0 lrNil'))
        check(f'declaration im{theorem}0 failed type checking')
    path.write_text(source)
    check()
    path.write_text(source.replace('icc3', 'ic00', 1))
    check("declaration imBytes0 failed type checking")
    (d / page).write_text(source)
    check()
    # Operand decoding does not establish the Form operation/tag equality.
    wide, dump, ledger = fixture([alu('A i 0 8 4801c8', 'c i 3456789012345678 8 48b97856341290785634')])
    wrong = wide.replace('c i 345', 'c r 345')
    awk('Operands', wrong)
    quote(wrong, dump, ledger)
    check('declaration iocr failed type checking')
    quote(wide, dump, ledger)
    check()

    # Bypass the independent Operands gate only for stale plan fields.
    # RBP-16 and RBP-8 are both valid slots, as are both jump indices.
    signed = ['k r 10 16 488b45f0', 'c i ffffffff80000001 16 48c7c101000080',
              'A i 0 16 4801c8', 'm w 8 16 488945f8']
    operands, data, rows = fixture([signed, ['H j 0 16 ebec']])
    quote(operands, data, rows)
    check()
    for original, section, recipe, old, new in (
        (wide, dump, ledger, '3456789012345678', '3456789012345679'),
        (operands, data, rows, 'ffffffff80000001', 'ffffffff80000000'),
        (operands, data, rows, 'k r 10 ', 'k r 8 '),
        (operands, data, rows, 'H j 0 ', 'H j 1 '),
    ):
        quote(original.replace(old, new), section, recipe)
        check('declaration imProduce0 failed type checking')
    # The same low four bytes cannot represent the positive 64-bit value.
    quote(operands.replace('ffffffff80000001', '80000001'), data, rows,
          'literal does not fit')

    # The 32-site cut falls inside ADD. Delay it until writeback.
    jumps = [[f'H j {i:x} 8 ebfe'] for i in range(31)]
    quote(*fixture(jumps + [add, ['H j 23 8 ebfe']]))
    inventory = check()
    for name in ('imMatch0', 'imProduce0', 'imDirect0', 'imVisible0',
                 'imMatch35', 'imProduce35', 'imInputs35', 'imDirect35',
                 'imVisible35', 'imJoin35', 'imReady0', 'imPort0', 'imWhole0'):
        if name not in inventory:
            raise AssertionError(inventory)

    # The independent dimensions are witnessed on the actual page. Neither
    # changing a count nor reversing the unit order can reuse the proof.
    unit = d / 'BoundUnit0.form'
    source = unit.read_text()
    for which in (1, 2):
        pieces = source.split('(refl Nat ', 2)
        pieces[which] = 'zero)' + pieces[which].split(')', 1)[1]
        unit.write_text('(refl Nat '.join(pieces))
        run(form, '--check', unit, reject='declaration extent0 failed type checking')
    unit.write_text(source)
    # Equal-dimensional first two units, but a jump from the second
    # into the last site of the first. A count check cannot see a swap.
    rows = [[f'H j {i:x} 8 ebfe'] for i in range(1250)]
    rows[512] = ['H j 1ff 8 ebfc']
    quote(*fixture(rows))
    if check()[-1] != 'imWhole0':
        raise AssertionError('no whole-image rule')
    units = (d / 'units').read_text().splitlines()
    if units != ['BoundUnit0.form', 'BoundUnit512.form', 'BoundUnit1024.form', 'BoundWhole.form']:
        raise AssertionError(units)
    rule = d / 'BoundWhole.form'
    source = rule.read_text()
    wrong, n = re.subn(r'slabMerge (m0) (m[0-9]+)', r'slabMerge \2 \1', source)
    if n != 1:
        raise AssertionError(source[-500:])
    rule.write_text(wrong)
    run(form, '--check', rule, reject='declaration imWhole0 failed type checking')

    # Also discharge the rule with two concrete proofs in one invocation.
    # Make only the file cut smaller in this fixture so both sides fit the
    # native term arena, keeping the production quote and page algorithms.
    small = d / 'Small.awk'
    small.write_text((SCRIPTS / 'QuoteModel.awk').read_text().replace('>98000', '>1'))
    rows[32] = ['H j 1f 8 ebfc']
    quote(*fixture(rows[:64]), adapter=small)
    check()
    applied = d / 'Applied.form'
    whole = '''import BoundUnit0
import BoundUnit32
import BoundWhole
theorem applied : SlabDone (slabPair imBlock0 imBlock32)
  (add sites0 sites32) (add octets0 octets32) :=
  imWhole0 imBlock0 imBlock32 imPort0 imPort32
'''
    applied.write_text(whole)
    run(form, '--check', applied)
    applied.write_text(whole.replace('imPort32', 'imPort0'))
    run(form, '--check', applied, reject='declaration applied failed type checking')



def main(form=ROOT / 'form'):
    with tempfile.TemporaryDirectory() as tmp:
        exercise(Path(tmp), form)


if __name__ == '__main__':
    main()
