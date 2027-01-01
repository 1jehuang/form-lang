"""Check concrete production renderer transactions against DocumentSpec.form.

Only the byte bridge, process invocation and faithful quotation are trusted
here. There is no parser, layout or pixel oracle in the bridge. Form checks
both the input grammar and every proposed arithmetic witness, the entire run
encoding (including the background) and its pointwise meaning. This is a
claim about these observed invocations, not all executions of the executable.
"""
from hashlib import sha256
from itertools import groupby
import os
from pathlib import Path
from struct import pack, unpack_from
import subprocess
import tempfile
from typing import NamedTuple

FORM = Path(__file__).resolve().parents[1] / 'form'
HEADER = 4652  # sizeof(Reply), checked by render.c
BASE = bytes.fromhex('553c1900')  # Compression dictionary entry, also quoted in full.


class Case(NamedTuple):
    width: int
    height: int
    m: int
    h: int
    c: int

    def html(self):
        return (f'<style>body{{margin:0;background:#193c55}}div{{max-width:3{self.m}0px;'
                f'height:1{self.h}0px;margin:0 auto;background:#19ac7{self.c}}}</style>'
                '<body><div></div>').encode('ascii')

    def request(self):
        html = self.html()
        return pack('<4I', 0, self.width, self.height, len(html)) + html + bytes(4096)


# Narrow, exact, one spare pixel, two unequal gutters, equal gutters and a
# vertically clipped box with gutters. Commit to this inventory AND the spec,
# not the rendered output. Never infer the pin in the build.
CASES = (Case(160, 96, 9, 9, 0), Case(320, 100, 2, 0, 3), Case(321, 192, 2, 6, 3),
         Case(511, 192, 2, 2, 3), Case(540, 250, 0, 0, 9), Case(480, 96, 9, 7, 0))
PIN = 'c79cfa43eb2f5b916128eb9163fe079e11087dc120eea65b42deea6e63c43265'


def _opening(request):
    request = memoryview(request).cast('B')
    if len(request) != 16 + 131 + 4096:
        raise ValueError('browser: invalid document request length')
    op, width, height, count = unpack_from('<4I', request)
    if (op or count != 131 or any(request[-4096:]) or
            not 160 <= width <= 4096 or not 96 <= height <= 3072):
        raise ValueError('browser: invalid document open')
    html = request[16:-4096]
    # Witnesses only. The Form grammar still checks all 131 bytes.
    digits = [html[i] - 48 for i in (55, 68, 104)]
    if not all(0 <= d <= 9 for d in digits):
        raise ValueError('browser: invalid document digits')
    return Case(width, height, *digits), html


def _surface(case, response):
    response = memoryview(response).cast('B')
    size = 4 * case.width * case.height
    if len(response) != HEADER + size:
        raise ValueError('browser: truncated or trailing document frame')
    kind, top, _, _, _, _, _, count = unpack_from('<8I', response)
    if kind or top or count != size:
        raise ValueError('browser: invalid document frame header')
    return response[HEADER:]


def _capture(exe, case):
    request = case.request()
    result = subprocess.run([exe, '--renderer'], input=request, env={},
                            capture_output=True, timeout=10)
    if result.returncode or result.stderr:
        raise ValueError(f'browser: isolated document render failed at {case.width}x{case.height}')
    return request, result.stdout


def _runs(case, pixels):
    """Lossless RLE: equal consecutive rows, then equal consecutive words.

    No geometry or colors from browser metadata. Even an isolated change to
    one high byte is a distinct run. Cap proof input on very noisy failures.
    """
    stride = 4 * case.width
    if len(pixels) != stride * case.height:
        raise ValueError('browser: invalid document byte count')
    runs = []
    top = 0
    for row, rows in groupby(pixels[i:i + stride] for i in range(0, len(pixels), stride)):
        bottom = top + sum(1 for _ in rows)
        left = 0
        for color, words in groupby(row[i:i + 4] for i in range(0, stride, 4)):
            right = left + sum(1 for _ in words)
            if color != BASE:
                if len(runs) >= 32:
                    raise ValueError('browser: oversized document evidence')
                runs.append((top, bottom, left, right, bytes(color)))
            left = right
        top = bottom
    # Re-expand the exact data being quoted. The first run wins, as in docRead.
    expanded = bytearray(BASE) * (case.width * case.height)
    for top, bottom, left, right, color in reversed(runs):
        for y in range(top, bottom):
            offset = y * stride
            expanded[offset + 4 * left:offset + 4 * right] = color * (right - left)
    if expanded != pixels:
        raise ValueError('browser: lossy document evidence')
    return runs


def _numbers(values):
    return ' '.join(map(str, values))


def _quote(html):
    # Quote individual bytes, independently of the grammar's chunk helpers.
    body = ''.join(f'put {b} (' for b in html) + 'z' + ')' * len(html)
    return 'fun (X : Type) (put : DocN -> X -> X) (z : X) =>\n  ' + body


def _natural(n):
    if n == 0:
        return 'docZero'
    if n % 2:
        return f'(docSucc {n - 1} {_natural(n - 1)})'
    return f'(docDouble {n // 2} {_natural(n // 2)})'


def _hint(rule, length, slack):
    return f'({rule} {length} {slack} {_natural(length)} {_natural(slack)})'


def _claim(index, case, html, pixels):
    runs = _runs(case, pixels)
    picture = f'docBase (docBgr {_numbers(BASE)})'
    for top, bottom, left, right, color in reversed(runs):
        picture = (f'docRun {top} {bottom} {left} {right} (docBgr {_numbers(color)}) '
                   f'(\n  {picture})')
    # Use the first measured run as a *candidate*, not an oracle. Extra or
    # missing runs fail the frame equation. Wrong endpoints fail DocCenter
    # or DocClip. A spurious slack cannot change the theorem's indices.
    _, bottom, left, right, _ = runs[0] if runs else (0, 0, 0, 0, BASE)
    w, v, m, h, c = case
    if left == 0 and right == w:
        center = _hint('DocCenter_narrow', w, max(0, 300 + 10 * m - w))
    else:
        rule = 'DocCenter_even' if right + left == w else 'DocCenter_odd'
        center = _hint(rule, left, right - left)
    if bottom == v:
        clip = _hint('DocClip_cut', v, max(0, 100 + 10 * h - v))
    else:
        clip = _hint('DocClip_fits', bottom, v - bottom)
    args = f'page{index} {w} {v} {m} {h} {c} {left} {right} {bottom} image{index}'
    return f'''
def page{index} : DocBytes :=
  {_quote(html)}
theorem input{index} : DocSameBytes (docHtml {m} {h} {c}) page{index} :=
  docRefl.{{2}} DocBytes page{index}
def image{index} : DocFrame :=
  {picture}
theorem frame{index} : DocSameFrame (docRectangle {left} {right} {bottom} {c}) image{index} :=
  docRefl.{{3}} DocFrame image{index}
theorem document{index} : DocChecked {args} :=
  docCheck {args} DocDigit_d{m} DocDigit_d{h} DocDigit_d{c} input{index}
    {center}
    {clip}
    frame{index}
'''


def _verify(source, cases, transactions, directory):
    spec = (Path(source) / 'DocumentSpec.form').read_bytes()
    inventory = b''.join(pack('<5I', *case) for case in CASES)
    if sha256(spec + b'\0' + inventory).hexdigest() != PIN:
        raise ValueError('browser: unapproved document specification or render cases')
    with tempfile.TemporaryDirectory(prefix='document-', dir=directory) as tmp:
        root = Path(tmp).resolve() / 'Observed.form'
        (root.parent / 'DocumentSpec.form').write_bytes(spec)
        claims = []
        for i, (planned, (request, response)) in enumerate(zip(cases, transactions, strict=True)):
            case, html = _opening(request)
            if planned is not None and case != planned:
                raise ValueError('browser: document differs from approved case')
            claims.append(_claim(i, case, html, _surface(case, response)))
        proof = 'import DocumentSpec\n' + ''.join(claims)
        root.write_text(proof, encoding='ascii')
        result = subprocess.run([FORM, '--check', root], cwd=root.parent, env={}, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT, text=True, timeout=30)
        checked = result.stdout.splitlines()
        complete = all(checked.count(f'checked document{i} by term') == 1 for i in range(len(cases)))
        if result.returncode or not claims or not complete:
            raise ValueError('browser: Form rejected document evidence\n' + result.stdout[-700:])
        return proof


def check_reply(source, request, response):
    """Check one raw local OPEN and its entire reply. Return replayable Form source.

    `source` contains the pinned DocumentSpec.form. The caller supplies the
    two byte strings, including headers and the zero query. Unlike check(),
    this verifies the bytes' relationship only, not which process sent them.
    """
    return _verify(source, [None], [(request, response)], os.getenv('JCODE_SCRATCH_DIR'))


def check(exe, source):
    """Run on the just-linked private executable, before any publication."""
    transactions = (_capture(exe, case) for case in CASES)
    _verify(source, CASES, transactions, Path(source).parent)
