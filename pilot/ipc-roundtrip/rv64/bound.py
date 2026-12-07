"""Independent restricted RV64 path checker. Never branch on an unknown word.
See bound.md for the machine contract and trusted pieces. Run with normal Python.
"""
import struct
import subprocess
import sys
from pathlib import Path


def require(ok, why):
    if not ok:
        raise ValueError(why)


def signed(n, bits):
    return (n ^ (1 << (bits - 1))) - (1 << (bits - 1))


def check(path):
    data = Path(path).read_bytes()
    require(data[:6] == b'\x7fELF\x02\x01' and struct.unpack_from('<H', data, 18)[0] == 243, 'not RV64 LE')
    off, = struct.unpack_from('<Q', data, 32)
    size, count = struct.unpack_from('<HH', data, 54)
    segments = []
    for i in range(count):
        typ, flags, pos, va, pa, length, _, _ = struct.unpack_from('<IIQQQQQQ', data, off + i * size)
        if typ == 1:
            require(va == pa, 'not identity loaded')
            segments.append((va, va + length, pos, flags))

    def image(a, n, executable=False):
        for lo, hi, pos, flags in segments:
            if lo <= a and a + n <= hi and (not executable or flags & 1):
                return int.from_bytes(data[pos + a-lo:pos + a-lo+n], 'little')
        raise ValueError(f'not in image: {a:#x}')

    sy = {f[2]: int(f[0], 16) for line in subprocess.check_output(['nm', path], text=True).splitlines()
          if len(f := line.split()) == 3}
    word = (1 << 64) - 1
    payload = object()  # Arbitrary word, copied without inspecting it.
    r = [object() for _ in range(32)]
    r[0], r[10] = 0, payload
    state, pcs = sy['state'], sy['pcs']
    code = [sy['a_code'], sy['b_code']]
    private = [sy['a_data'], sy['b_data']]
    mem = {state: 0, pcs + 8: sy['b_reply'] + 4}
    mutable = {state, pcs, pcs + 8, private[1] + 8}
    # These four words are immutable ELF initializers, not guessed addresses.
    for a in range(pcs + 16, pcs + 48, 8):
        mem[a] = image(a, 8)
    csr = {0x3b0: (code[0] >> 2) | 511, 0x3b1: (private[0] >> 2) | 511}
    def page(c):
        n = csr[c]
        require(n & 1023 == 511, 'not an aligned 4 KiB NAPOT entry')
        return (n & ~511) << 2

    pc, mode, retired, traps = sy['a_send'], 'U', 0, []
    while pc != sy['a_return']:
        require(retired < 512 and pc % 4 == 0, 'nontermination or bad fetch')
        if mode == 'U':
            require(page(0x3b0) <= pc < page(0x3b0) + 4096, 'user instruction outside current RX page')
        inst = image(pc, 4, True)
        op, rd, f, s1, s2 = inst & 127, inst >> 7 & 31, inst >> 12 & 7, inst >> 15 & 31, inst >> 20 & 31
        hi, imm = inst >> 25, signed(inst >> 20, 12)
        a, b, nxt = r[s1], r[s2], pc + 4
        if inst == 0x73:
            require(mode == 'U', 'nonuser ECALL')
            traps.append(pc)
            csr.update({0x341: pc, 0x342: 8, 0x300: 0})  # Only MPP is observed, zero for U.
            mode, pc = 'M', sy['trap']
            continue
        if inst == 0x30200073:
            require(mode == 'M', 'unprivileged MRET')
            mode, nxt = 'U', csr[0x341]
        elif op == 0x73 and mode == 'M' and f == 2 and s1 == 0 and inst >> 20 in (0x341, 0x342, 0x300):
            r[rd] = csr[inst >> 20]
        elif op == 0x73 and mode == 'M' and f == 1 and rd == 0 and inst >> 20 in (0x341, 0x3b0, 0x3b1):
            csr[inst >> 20] = a
        elif op == 0x17:
            r[rd] = pc + signed(inst & 0xfffff000, 32)
        elif op == 0x13 and f == 0:
            r[rd] = a + imm
        elif op == 0x13 and f == 1 and inst >> 26 == 0:
            r[rd] = a << (imm & 63)
        elif op == 0x33 and (hi, f) in ((0, 0), (32, 0), (0, 3), (0, 7)):
            require(isinstance(a, int) and isinstance(b, int), 'symbolic ALU operand')
            r[rd] = {(0, 0): a+b, (32, 0): a-b, (0, 3): int(a < b), (0, 7): a & b}[hi, f]
        elif op in (3, 0x23) and f == 3:
            addr = (a + (imm if op == 3 else signed((hi << 5) | rd, 12))) & word
            require(addr % 8 == 0, 'unaligned access')
            if mode == 'U':
                require(page(0x3b1) <= addr <= page(0x3b1) + 4088, 'outside RW page')
            if op == 3:
                r[rd] = mem[addr]  # Fail on dependencies not specified at entry.
            else:
                require(addr in mutable, 'unexpected write')
                mem[addr] = b
        elif op == 0x63 and f in (0, 1):
            require(isinstance(a, int) and isinstance(b, int), 'symbolic control dependency')
            disp = ((inst >> 31) << 12) | ((inst >> 7 & 1) << 11) | ((inst >> 25 & 63) << 5) | ((inst >> 8 & 15) << 1)
            if (a == b) == (f == 0):
                nxt = pc + signed(disp, 13)
        elif op == 0x6f:
            disp = ((inst >> 31) << 20) | ((inst >> 12 & 255) << 12) | ((inst >> 20 & 1) << 11) | ((inst >> 21 & 1023) << 1)
            r[rd], nxt = pc+4, pc + signed(disp, 21)
        elif op == 0x67 and f == 0:
            r[rd], nxt = pc+4, (a+imm) & ~1
        else:
            raise ValueError(f'unsupported {inst:#x} at {pc:#x}')
        if isinstance(r[rd], int):
            r[rd] &= word
        r[0], pc, retired = 0, nxt & word, retired+1
    require(mode == 'U' and mem[state] == 0 and page(0x3b0) == code[0] and page(0x3b1) == private[0], 'wrong return context')
    require(r[10] is payload and mem[private[1]+8] is payload and traps == [sy['a_send'], sy['b_reply']], 'incomplete delivery')
    return retired


if __name__ == '__main__':
    expected = check(sys.argv[1])
    require(expected == 175, f'updated symbolic cost {expected}: review the performance contract')
    print('RV64 subset model: retired instructions for arbitrary starting payload:', expected)
