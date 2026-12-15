"""Test oracle for bootstrap/parse.form. Never used by the build or the isolated kit."""
import re
import struct


_PAIR = struct.Struct('<QQ')
_SORTS = {b'Prop': 0, b'Type': 1}
_SORTS.update({f'Type{i}'.encode(): i + 1 for i in range(1, 31)})
_KEYWORDS = {b'def', b'theorem', b'forall', b'fun', b'by', b'term'}
_TOKEN = re.compile(rb'[A-Za-z_]\w*|:=|=>|->|[^ \t]')


def _tokens(line):
    end = 0
    for match in _TOKEN.finditer(line.removesuffix(b'\n').removesuffix(b'\r')):
        yield match[0], match.start() > end  # Application requires a space.
        end = match.end()


def _nest(depth):
    if depth >= 128:
        raise ValueError('term too deep')
    return depth + 1


class _Parser:
    def __init__(self, line, names, remaining):
        self.tokens = _tokens(line)
        self.token, self.spaced = next(self.tokens, (b'', False))
        self.names = names
        self.scope = []
        self.code = bytearray()
        self.remaining = remaining

    def take(self, expected=None):
        token = self.token
        if expected is not None and token != expected:
            raise ValueError(f'expected {expected.decode()}')
        self.token, self.spaced = next(self.tokens, (b'', False))
        return token

    def name(self):
        name = self.take()
        if (not re.fullmatch(rb'[A-Za-z_]\w*', name) or name in _KEYWORDS
                or name == b'Prop' or re.fullmatch(rb'Type\d*', name)):
            raise ValueError('expected term identifier')
        return name

    def emit(self, op, arg=0):
        if not self.remaining:
            raise ValueError('too many term instructions')
        self.remaining -= 1
        self.code.extend(_PAIR.pack(op, arg))

    def atom(self, depth):
        if self.token == b'(':
            self.take()
            depth = self.term(_nest(depth))
            self.take(b')')
        elif self.token in _SORTS:
            self.emit(0, _SORTS[self.take()])
        else:
            name = self.name()
            for index, local in enumerate(reversed(self.scope), 1):
                if name == local:
                    self.emit(1, index)
                    break
            else:
                if name not in self.names:
                    raise ValueError(f'unknown term name: {name.decode()}')
                self.emit(2, self.names[name])
        return depth

    def binder(self, kind, depth):
        depth = _nest(depth)
        self.take(b'(')
        name = self.name()
        self.take(b':')
        domain = self.term(depth)
        self.take(b')')
        self.emit(3)
        self.scope.append(name)
        if self.token == b'(':
            body = self.binder(kind, depth)
        else:
            self.take(b',' if kind == b'forall' else b'=>')
            body = self.term(depth)
        self.scope.pop()
        self.emit(4 if kind == b'forall' else 5)
        return max(domain, body)

    def term(self, depth=0):
        # Return the deepest point, since each new application wraps its left side.
        if self.token in (b'forall', b'fun'):
            return self.binder(self.take(), depth)
        deepest = self.atom(depth)
        while self.spaced and self.token not in (b')', b'by', b':=', b'->'):
            deepest = max(_nest(deepest), self.atom(depth + 1))
            self.emit(6)
        if self.token == b'->':
            self.take()
            self.emit(3)
            self.scope.append(None)  # An arrow shifts indices without binding a name.
            deepest = max(_nest(deepest), self.term(depth + 1))
            self.scope.pop()
            self.emit(4)
        return deepest

    def declaration(self):
        kind = self.take()
        if kind not in (b'def', b'theorem'):
            raise ValueError('expected def or theorem')
        name = self.name()
        if name in self.names:
            raise ValueError('duplicate declaration name')
        self.take(b':')
        self.term()
        if kind == b'def':
            self.take(b':=')
        else:
            self.take(b'by')
            self.take(b'term')
        self.term()
        if self.token:
            raise ValueError('trailing term tokens')
        self.emit(7 if kind == b'def' else 8)
        return name


class Module:
    def __init__(self):
        self._names = {}
        self._code = bytearray()

    def add(self, line: bytes) -> bytes:
        if len(self._names) >= 16384:
            raise ValueError('too many term declarations')
        parser = _Parser(line, self._names, 131072 - len(self._code) // _PAIR.size)
        name = parser.declaration()
        # Only a complete declaration becomes visible to subsequent lines.
        self._names[name] = len(self._names) + 1
        self._code.extend(parser.code)
        return name

    def frame(self) -> bytes:
        return struct.pack('<Q', len(self._code) // _PAIR.size) + self._code
