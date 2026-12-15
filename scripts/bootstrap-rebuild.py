"""Test-only reference interpreter for the shipped stage1 subset of Form ISA.

The image is instruction memory, not a program to compare against here.
See SelfHost.ser, Sys/Encode.lean and Isa.execB/stepI.
"""
from collections import defaultdict
from pathlib import Path
from struct import iter_unpack, pack
import sys

TXT, IN, OUT = 0x80000, 0x100000, 0x200000


def serialize(text):
    """Adapt the one-node-per-line stage1 printer format to the compiler ABI."""
    from form_prefix import canonical
    pending = 1
    words = []
    for line in text.splitlines():
        tag, *args = line.split()
        if not pending or any(not x.isdecimal() for x in args):
            raise ValueError(f'invalid node: {line}')
        pending -= 1
        operands = list(map(int, args))
        if tag == 'A':
            if not operands or len(operands) != 1 + 4 * operands[0]:
                raise ValueError(f'invalid assembly node: {line}')
            for i in range(1, len(operands), 4):
                if not canonical(*operands[i:i+4]):
                    raise ValueError('noncanonical assembly record')
            words.extend([4, *operands])
        elif tag in ('S', 'I', 'W'):
            if len(args) != int(tag != 'S'):
                raise ValueError(line)
            pending += 1 if tag == 'W' else 2
            words.extend([{'S': 1, 'I': 2, 'W': 3}[tag], *operands])
        else:
            op = {'L': 0, 'P': 1, 'M': 2, 'R': 3, 'T': 4}[tag]
            if len(args) != (3 if op in (1, 2) else 2):
                raise ValueError(line)
            words.extend([0, op, *operands])
            if len(args) == 2:
                words.append(0)
    if pending:
        raise ValueError('incomplete stage1 source')
    return words


def encode(words):
    return b''.join(pack('<Q', w) for w in words)


def execute(image, source, fuel=5_000_000, *, text=False, trace_elf=False):
    code = list(iter_unpack('<4Q', image))
    mem = dict(enumerate(source, TXT if text else IN))
    r = defaultdict(int)
    pc = 0
    for steps in range(fuel):
        if pc == len(code):
            # Use the compiler's output cursor, never the expected image size.
            end = mem.get(OUT-1, 0) if text else r[9]
            if not OUT <= end <= OUT + 4 * len(source) or (end-OUT) % 4:
                raise ValueError('invalid output cursor')
            form = encode(mem[i] for i in range(OUT, end))
            if trace_elf:
                if form != image:
                    raise ValueError('compiler failed to reproduce its own Form instructions')
                base = 0x500000
                stop = mem[base-1]
                if not base + 0x1400 < stop <= base + 0x1400 + 0xec000//4:
                    raise ValueError('invalid self-compiled native cursor')
                print(f'Self-trace: highest data word {max(mem):#x}, {steps} Form instructions')
                return b''.join(pack('<I', mem[i]) for i in range(base, stop)), steps
            return form, steps
        if not 0 <= pc < len(code):
            raise ValueError(f'invalid pc: {pc}')
        op, a, b, c = code[pc]
        if trace_elf and op in (3, 4):
            addr = r[b if op == 3 else a]
            if addr >= 2**24 or 0x1000 <= addr < 0x1200:
                raise ValueError(f'unmapped address or UART access at {pc}: {addr}')
        delta = 1
        if op == 0:
            r[a] = b
        elif op == 1:
            r[a] = r[b] + r[c]
            if trace_elf and r[a] >= 2**64:
                raise ValueError(f'RV64 addition overflow at {pc}')
        elif op == 2:
            r[a] = max(0, r[b] - r[c])
        elif op == 3:
            r[a] = mem.get(r[b], 0)
        elif op == 4:
            mem[r[a]] = r[b]
        elif op == 6:
            if r[a] == 0:
                delta = -c if b else c
        elif op == 7:
            delta = -b if a else b
        else:
            raise ValueError(f'unsupported opcode {op} at {pc}')
        pc += delta
    raise ValueError('Form execution exhausted fuel')


if __name__ == '__main__':
    if sys.argv[1] == '--self-trace':
        # Empirical check of every dynamic Safe premise on the pinned input.
        compiler, text, output = map(Path, sys.argv[2:])
        result, _ = execute(compiler.read_bytes(), text.read_bytes(), 50_000_000,
                            text=True, trace_elf=True)
        output.write_bytes(result)
        sys.exit(0)
    if sys.argv[1] == '--serialized':
        compiler, serialized, output = map(Path, sys.argv[2:])
        words = [v for v, in iter_unpack('<Q', serialized.read_bytes())]
        result, count = execute(compiler.read_bytes(), words)
        output.write_bytes(result)
        print(f'Form replay: {len(result)} bytes, {count} steps')
        sys.exit(0)
    if sys.argv[1] in ('--text', '--replay'):
        # Replay is only for the pinned, Sys-validated bootstrap fixtures.
        # Arbitrary text sent to the legacy Form VM still needs its adapter.
        compiler, text, output = map(Path, sys.argv[2:])
        data = text.read_bytes()
        if sys.argv[1] == '--text':
            from form_prefix import check_prefix
            check_prefix(data)
        else:
            from hashlib import sha256
            pins = Path(__file__).resolve().parents[1]/'bootstrap/replay.sha256'
            if sha256(data).hexdigest() not in {line.split()[0] for line in pins.read_text().splitlines()}:
                sys.exit('unrecognized bootstrap fixture')
        result, count = execute(compiler.read_bytes(), data, text=True)
        output.write_bytes(result)
        print(f'Form frontend: {compiler}({text}) -> {output} ({len(result)} bytes, {count} steps)')
        sys.exit(0)
    compiler, text, serialized, output = map(Path, sys.argv[1:])
    source = serialize(text.read_text('ascii'))
    serialized.write_bytes(encode(source))
    result, count = execute(compiler.read_bytes(), source)
    output.write_bytes(result)
    print(f'Form: {compiler}({serialized}) -> {output} ({len(result)} bytes, {count} steps)')
