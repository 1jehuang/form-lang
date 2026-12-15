"""Test-only reference lowering for bootstrap/registers.form.

All arithmetic and comparisons are evaluated by the guest. Subtraction saturates.
A short conditional skips a direct jump so branches can cross large blocks.
"""
import re


_NAME = re.compile(rb'[a-zA-Z_]\w*')
_WORD = re.compile(rb'[a-zA-Z_]\w*|[0-9]+|\S')


class Assembler:
    def __init__(self, names):
        if not 1 <= len(names) <= 26 or len(set(names)) != len(names) or not all(
                _NAME.fullmatch(n) and n not in (b'if', b'goto', b'registers') for n in names):
            raise ValueError('expected 1..26 distinct register names')
        self.registers = {n: i for i, n in enumerate(names)}
        self.code = []
        self.labels = {}
        self.jumps = {}

    def tmp(self):
        if self.next_reg >= 27:
            raise ValueError('not enough scratch registers for expression')
        self.next_reg += 1
        return self.next_reg - 1

    def emit(self, op, a, b, c=0):
        self.code.append((op, a, b, c))
        return a

    def expression(self, text):
        tokens = iter(_WORD.findall(text))
        look = next(tokens, None)

        def atom(depth):
            nonlocal look
            if depth > 16:
                raise ValueError('too many nested loads')
            token, look = look, next(tokens, None)
            if token == b'[':
                address = expr(depth + 1)
                if look != b']':
                    raise ValueError('missing ] in word load')
                look = next(tokens, None)
                dst = address if address >= len(self.registers) else self.tmp()
                return self.emit(3, dst, address)
            if token in self.registers:
                return self.registers[token]
            if token and token.isdigit() and len(token) <= 20 and int(token) < 2**64:
                return self.emit(0, self.tmp(), int(token))
            raise ValueError(f'expected register or word, got {token!r}')

        def expr(depth):
            nonlocal look
            left = atom(depth)
            while look in (b'+', b'-'):
                op, look = look, next(tokens, None)
                right = atom(depth)
                # A private operand can be overwritten on its last use.
                dst = next((r for r in (left, right) if r >= len(self.registers)), None)
                if dst is None:
                    dst = self.tmp()
                self.next_reg = dst + 1
                left = self.emit(1 if op == b'+' else 2, dst, left, right)
            return left

        value = expr(0)
        if look is not None:
            raise ValueError('trailing word expression')
        return value

    def test(self, left, op, right):
        a, b = self.expression(left), self.expression(right)
        if op in (b'<', b'>='):
            a, b = b, a
        # (a - b) is zero iff a <= b, regardless of unsigned wraparound.
        cond = self.emit(2, self.tmp(), a, b)
        if op in (b'==', b'!='):
            other = self.emit(2, self.tmp(), b, a)
            self.emit(1, cond, cond, other)
        self.emit(6, cond, 0, 2)
        if op in (b'==', b'<=', b'>='):
            self.emit(7, 0, 2)

    def statement(self, line):
        self.next_reg = len(self.registers)
        if line.endswith(b':'):
            label = line[:-1]
            if not _NAME.fullmatch(label) or label in self.labels:
                raise ValueError('invalid or duplicate label')
            self.labels[label] = len(self.code)
            return
        jump = re.fullmatch(rb'(?:if\s+(.+?)\s*(==|!=|<=|>=|<|>)\s*(.+?)\s+)?goto\s+([a-zA-Z_]\w*)', line)
        if jump:
            left, op, right, label = jump.groups()
            if op:
                self.test(left, op, right)
            self.jumps[len(self.code)] = label
            self.emit(7, 0, 0)
            return
        target, sep, value = line.partition(b'=')
        target = target.strip()
        if not sep:
            raise ValueError('expected assignment, label or jump')
        if target.startswith(b'[') and target.endswith(b']'):
            self.emit(4, self.expression(target[1:-1]), self.expression(value))
        elif target in self.registers:
            src = self.expression(value)
            dst = self.registers[target]
            if src >= len(self.registers):
                # The final expression instruction produces a private temporary.
                op, _, a, b = self.code[-1]
                self.code[-1] = (op, dst, a, b)
            else:
                # Copies use the same two records even when both names alias.
                self.emit(1, dst, src, self.emit(0, self.tmp(), 0))
        else:
            raise ValueError('unknown destination register')

    def finish(self):
        if not self.code:
            raise ValueError('empty named program')
        for pc, name in self.jumps.items():
            if name not in self.labels:
                raise ValueError(f'unknown label {name!r}')
            offset = self.labels[name] - pc
            self.code[pc] = (7, int(offset < 0), abs(offset), 0)
        rows = [b'A %d' % len(self.code)]
        rows.extend(b'%d %d %d %d' % ins for ins in self.code)
        return b'\n'.join(rows)


def lower(lines):
    assembler = Assembler(lines[0].split()[1:])
    for line in lines[1:]:
        try:
            assembler.statement(line)
        except ValueError as error:
            raise ValueError(f'{error} in {line[:100]!r}') from error
    return assembler.finish()
