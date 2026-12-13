"""Lean-free text adapter admission. See Stage2.PrefixCheck.scan.

Only check through the first complete statement. The production compiler's
own span guard must reject trailing tokens. This adapter is not a substitute
for validating inside a standalone compiler binary.
"""
from pathlib import Path
import re
import struct
import sys


TOKENS = re.compile(rb'[SIWALPMRTF]|[0-9]+')
MAX_WORD = (1 << 64) - 1


def canonical(op, a, b, c):
    """Four-word records must round-trip via Isa.decode1 then Isa.encode."""
    if op in (0, 3, 4):
        return c == 0
    if op in (1, 2):
        return True
    if op == 5:
        return a == b == c == 0
    if op == 6:
        return b == 0 or (b == 1 and c != 0)
    if op == 7:
        return c == 0 and (a == 0 or (a == 1 and b != 0))
    return op in (8, 9) and c <= 2


def check_prefix(text):
    if not 0 < len(text) < 0x80000 or 0 in text:
        raise ValueError('invalid compiler text span: empty, embedded NUL or input reaches IN')
    tokens = (m[0] for m in TOKENS.finditer(text))

    def number():
        digits = next(tokens, b'')
        if not digits.isdigit():
            raise ValueError('invalid compiler prefix: missing operand')
        # A valid all-zero field can exceed Python's integer digit limit.
        digits = digits.lstrip(b'0') or b'0'
        if len(digits) > 20 or (word := int(digits)) > MAX_WORD:
            raise ValueError('invalid compiler prefix: word outside RV64 range')
        return word

    pending = 1
    while pending:
        tag = next(tokens, b'')
        if not tag or tag.isdigit():
            raise ValueError('invalid compiler prefix: expected statement')
        pending -= 1
        if tag in (b'S', b'I', b'W'):
            if tag != b'S':
                number()
            pending += 1 if tag == b'W' else 2
        elif tag == b'A':
            for _ in range(number()):
                if not canonical(number(), number(), number(), number()):
                    raise ValueError('invalid compiler prefix: noncanonical assembly record')
        elif tag != b'F':
            number()
            number()
            if tag in (b'P', b'M'):
                number()


if __name__ == '__main__':
    source, output = map(Path, sys.argv[1:])
    data = source.read_bytes()
    try:
        check_prefix(data)
    except ValueError as err:
        sys.exit(str(err))
    output.write_bytes(b''.join(struct.pack('<Q', c) for c in data + b'\0'))
