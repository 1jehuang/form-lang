"""Regenerate the word templates of FormLang/KProcessEmit.form (dev tool).

Evaluates `kaAsm (compile (processM MARK 1 o))` and `kaAsm (compile
(eligible 1))` with ./form --eval, with the guard bound replaced by a
marker word, and writes each image as a WEL template: `wp1 zero` at the
marker, `wk kpC<k>` elsewhere. Nothing here is trusted. KProcessEmit.form
proves each template equal to the compiled statement by `eq_refl`, so a
wrong template is rejected by ./form --check.
"""
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
MARK = 200
OPS = ('kpStage', 'kpFinish', 'kpExit', 'kpReap')
CHUNK = 24


def unary(term: str) -> list[int]:
    toks = re.findall(r'\(|\)|[A-Za-z0-9_]+', term)
    out, pos = [], 0

    def nat():
        nonlocal pos
        n = 0
        while toks[pos] == '(' and toks[pos + 1] == 'succ':
            pos += 2
            n += 1
        assert toks[pos] == 'zero', toks[pos:pos + 3]
        pos += 1 + n
        return n
    while toks[pos] == '(':
        assert toks[pos + 1] == 'cons'
        pos += 2
        out.append(nat())
    assert toks[pos] == 'nil'
    return out


def evaluate() -> list[list[int]]:
    body = ['import KProcessStmt', 'import KAdmissionEmit',
            f'def kpMark : Nat := add (mul ten (mul ten two)) zero']
    names = []
    for i, op in enumerate(OPS):
        body.append(f'def kpG{i} : NList := kaAsm (compile (processM kpMark one {op}))')
        names.append(f'kpG{i}')
    body.append('def kpG4 : NList := kaAsm (compile (eligible one))')
    names.append('kpG4')
    out = []
    with tempfile.TemporaryDirectory() as tmp:
        for src in (ROOT / 'FormLang').glob('*.form'):
            shutil.copy(src, tmp)
        mod = Path(tmp) / 'KProcessGen.form'
        mod.write_text('\n'.join(body) + '\n', encoding='ascii')
        for n in names:
            r = subprocess.run([str(ROOT / 'form'), '--eval', str(mod), n], capture_output=True, text=True)
            if r.returncode or not r.stdout.startswith('('):
                sys.exit(r.stdout + r.stderr)
            out.append(unary(r.stdout))
    return out


def chunks(name: str, words: list[int], marked: bool) -> list[str]:
    if marked:
        assert words.count(MARK) == 1, name
    else:
        assert MARK not in words, name
    parts = [words[i:i + CHUNK] for i in range(0, len(words), CHUNK)]
    lines = []
    for j in reversed(range(len(parts))):
        tail = f'{name}_{j + 1}' if j + 1 < len(parts) else 'wnil'
        items = ''.join(f'(wcons {"(wp1 zero)" if w == MARK else f"(wk kpC{w})"} ' for w in parts[j])
        lines.append(f'def {name}_{j} : WEL := {items}{tail}' + ')' * len(parts[j]))
    # Tails first: each chunk refers to the next one.
    return lines, max(w for w in words if w != MARK)


def main() -> None:
    images = evaluate()
    defs, top = [], 0
    for i, words in enumerate(images):
        lines, m = chunks(f'kpWes{i}', words, i < 4)
        defs += lines
        top = max(top, m)
    consts = ['def kpC0 : Nat := zero'] + [f'def kpC{k} : Nat := succ kpC{k - 1}' for k in range(1, top + 1)]
    out = ROOT / 'FormLang' / 'KProcessEmit.form'
    text = out.read_text(encoding='ascii')
    begin, end = '# BEGIN GENERATED (scripts/kprocess/gen_emit.py)\n', '# END GENERATED\n'
    head, rest = text.split(begin)
    _, tail = rest.split(end)
    out.write_text(head + begin + '\n'.join(consts + defs) + '\n' + end + tail, encoding='ascii')


if __name__ == '__main__':
    main()
