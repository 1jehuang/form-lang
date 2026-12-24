"""Exercise the post-extraction image gates, not ELF or ledger authentication."""
import os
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

    def quote(content, reject=None):
        (d / 'image').write_text(content)
        awk('QuoteModel', DUMP, 'image', '-', reject=reject)

    quote(image.replace('site 1 ', 'site 0 '), 'invalid site')
    quote(image.rsplit('site 3', 1)[0], 'extra byte')
    quote(image)
    page, = (d / 'pages').read_text().splitlines()

    def check(reject=None):
        log = run(form, '--check', page, reject=reject)
        if not reject:
            for name in ('imBytes0', 'imLink0', 'imRun0', 'imAccount0'):
                if f'checked {name} by term' not in log:
                    raise AssertionError(log[-500:])

    check()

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

    # Small pages keep mismatches within the checker budget. Both ADD
    # and AND have charge i, so swapping the entire typed site preserves it.
    for hex_text, sites, edit in (
        ('4801c8 4821c8', ['A i 0 0 4801c8', 'B i 0 0 4821c8'],
         ('ioAi (se_A', 'ioBi (se_B')),
        ('48c7c100000000', ['c i 0 0 48c7c100000000'],
         ('se_cImm ib00 ib00', 'se_cImm ib00 ib01')),
        ('ebfe', ['H j 0 0 ebfe'], ('se_HShort ib00 ibfe', 'se_HShort ib00 ibff')),
    ):
        text = bytes.fromhex(hex_text)
        fixture = image.splitlines()[0] + f'\ntext 401000 {len(text)} 0 {len(sites)}\n'
        for i, site in enumerate(sites):
            fixture += f'site {i} {0x401000 + 3*i:x} {site} sample {i}\n'
        awk('Operands', fixture)
        (d / 'image').write_text(fixture)
        awk('QuoteModel', text.hex(' ') + '\n', 'image', '-')
        check()
        reject_edits(edit)

    # Change the image alone, leaving the separately quoted section intact.
    # Keep the mismatch small: budget exhaustion is not a type rejection.
    tiny = HEADER.replace('12 40100f', '1 401000') + '401000 - t - 0 @raw 0 c3\nBYTES\nc3\n'
    (d / 'image').write_text(awk('Model', tiny))
    awk('QuoteModel', 'c3\n', 'image', '-')
    check()
    # Same tiny return, but with an execution proof for the wrong context.
    path = d / page
    source = path.read_text()
    changed = source.replace('(imRun0 b l r)', '(imRun0 b r l)')
    if changed == source:
        raise AssertionError('missing execution receipt')
    path.write_text(changed)
    check('declaration imAccount0 failed type checking')
    path.write_text(source)
    check()
    path.write_text(source.replace('icc3', 'ic00', 1))
    check("declaration imBytes0 failed type checking")
    (d / page).write_text(source)
    check()
    # Operand decoding does not establish the Form operation/tag equality.
    wrong = image.replace('c i 345', 'c r 345')
    awk('Operands', wrong)
    quote(wrong)
    check("declaration iocr failed type checking")
    quote(image)
    check()


def main(form=ROOT / 'form'):
    with tempfile.TemporaryDirectory() as tmp:
        exercise(Path(tmp), form)


if __name__ == '__main__':
    main()
