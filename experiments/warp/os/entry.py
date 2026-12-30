"""Raw integer operations of Entry.form and FpEntry.form only, not a JIT.

The caller first checks the complete fixed entry windows, then decodes the
actual displacements, addressing modes and control transfers. No input data
or generated Rust object can ever become part of this instruction stream.
"""

OPS = [
    "NOP",
    "MOV",
    "LEA",
    "PLUS",
    "MINUS",
    "BAND",
    "BOR",
    "BXOR",
    "CMP",
    "TEST",
    "SHL",
    "SHR",
    "INC",
    "DEC",
    "CMOVA",
    "PUSH",
    "POP",
    "LOOP",
    "CLC",
    "STC",
    "CALLSYS",
    "SYSRET",
    "IRET",
    "CLOCK",
    "RDM",
    "WRM",
    "RAND",
    "CPU",
    "READ",
    "WRITE",
    "MOVSB",
    "STOSB",
    "STOSQ",
    "SCASQ",
    "OUTSB",
    "IDT",
    "TSS",
    "INVL",
    "SAVE",
    "RESTORE",
    "STOP",
    "ZEXT",
]
HEADER = "enum { " + ", ".join("HW_" + x + f"={128 + i}" for i, x in enumerate(OPS)) + " };\n"
ZERO = 31


def pack(op, dst=ZERO, src=ZERO, size=8, mode=0, off=0, imm=0):
    # bits 8..12 destination, 13..17 source, 18..21 width in bytes,
    # 22 memory destination, 23 memory source, 24 immediate source.
    head = (128 + OPS.index(op)) | dst << 8 | src << 13 | size << 18 | mode << 22
    return head, (off & 0xFFFFFFFF) | ((imm & 0xFFFFFFFF) << 32)


def num(b):
    return int.from_bytes(b, "little", signed=True)


# No competing hardware accesses, floating-point or asynchronous interrupts
# in this bounded integer-only machine. Segments are flat. Unsupported HLT
# (idle waiting for a peripheral) and UD2 are terminal, never a successful exit.
SIMPLE = {
    "fa": "NOP",
    "fb": "NOP",
    "fc": "NOP",
    "dbe3": "NOP",
    "f9": "STC",
    "f8": "CLC",
    "0f05": "CALLSYS",
    "480f07": "SYSRET",
    "48cf": "IRET",
    "0f31": "CLOCK",
    "0f32": "RDM",
    "0f30": "WRM",
    "480fc7f0": "RAND",
    "0fa2": "CPU",
    "f3a4": "MOVSB",
    "f3aa": "STOSB",
    "f348ab": "STOSQ",
    "f348af": "SCASQ",
    "f36e": "OUTSB",
    "0f013f": "INVL",
    "480fae07": "SAVE",
    "480fae0f": "RESTORE",
    "f4": "STOP",
    "0f0b": "STOP",
    "400fb6c7": "ZEXT",
}


def veneer(ip, b, model, ips):
    pc = ip + len(b)
    if model == "v":
        return pack("NOP")
    if model != "-":
        raise ValueError("unexpected generated instruction in raw profile")
    if b == b"\xc3":
        return ord("y"), 0
    if b.hex() in SIMPLE:
        return pack(SIMPLE[b.hex()])
    if b[0] in (0xE4, 0xE6, 0xE7):
        return pack("READ" if b[0] == 0xE4 else "WRITE", off=b[1])
    if b[0] == 0xEA and b[-2:] == b"\x08\0":
        return ord("H"), ips[num(b[1:5])]
    branch = {0xE8: "C", 0xE9: "H", 0xEB: "H", 0x74: "I", 0x75: "J", 0x72: "K", 0x73: "N"}
    if b[0] in branch or b[:2] == b"\x0f\x85":
        return ord(branch.get(b[0], "J")), ips[pc + num(b[1:] if b[0] != 15 else b[2:])]
    if b[0] == 0xE2:
        return pack("LOOP", off=ips[pc + num(b[1:])])
    if b[:3].hex() == "0f011c":
        return pack("IDT", off=num(b[-4:]))
    if b.hex() == "0f00d8":
        return pack("TSS")
    if b[0] == 0x8E or b[:3].hex() in ("0f0115", "0fae14"):
        return pack("NOP")
    if b[:2] in (b"\x0f\x22", b"\x0f\x20"):
        ctl, reg = 16 + (b[2] >> 3 & 7), b[2] & 7
        return pack("MOV", ctl, reg) if b[1] == 0x22 else pack("MOV", reg, ctl)
    word = b[0] == 0x66
    if word:
        b = b[1:]
    rex = b[0] if 0x40 <= b[0] < 0x50 else 0
    if rex:
        b = b[1:]
    size = 8 if rex & 8 else 2 if word else 4
    op = b[0]
    if 0x50 <= op < 0x60:
        reg = (op & 7) + 8 * (rex & 1)
        return pack("PUSH", src=reg) if op < 0x58 else pack("POP", dst=reg)
    if op in (0x68, 0x6A):
        return pack("PUSH", mode=4, imm=num(b[1:]))
    if 0xB0 <= op <= 0xBF:
        return pack("MOV", op & 7, size=1 if op < 0xB8 else size, mode=4, imm=num(b[1:]))
    if op in (5, 13):
        return pack("PLUS" if op == 5 else "BOR", 0, size=size, mode=4, imm=num(b[1:]))
    if b[:2] == b"\x0f\x47":
        return pack("CMOVA", 0, 2, size)
    mod, ext, rm = b[1] >> 6, b[1] >> 3 & 7, b[1] & 7
    reg = ext + (8 if rex & 4 else 0)
    off, i, absolute = 0, 2, False
    if mod != 3 and rm == 4:
        if b[i] not in (0x24, 0x25):
            raise ValueError("unsupported raw SIB")
        rm, i, absolute = b[i] & 7, i + 1, True
    if mod == 0 and rm == 5:
        off, rm, i = num(b[i : i + 4]), ZERO, i + 4
        if ip >= 0x100125 and not absolute:
            off += pc
    elif mod in (1, 2):
        n = 1 if mod == 1 else 4
        off, i = num(b[i : i + n]), i + n
    if rex & 1:
        rm += 8
    mem = int(mod != 3)
    if op in (0x88, 0x89, 0x31, 0x39, 0x85, 0x09, 0x29):
        kind = {
            0x88: "MOV",
            0x89: "MOV",
            0x31: "BXOR",
            0x39: "CMP",
            0x85: "TEST",
            0x09: "BOR",
            0x29: "MINUS",
        }[op]
        return pack(kind, rm, reg, 1 if op == 0x88 else size, mem, off)
    if op in (0x8B, 0x8D, 0x0B, 0x3B):
        return pack(
            {0x8B: "MOV", 0x8D: "LEA", 0x0B: "BOR", 0x3B: "CMP"}[op], reg, rm, size, 2 * mem, off
        )
    if op == 0xFF:
        if ext == 6:
            return pack("PUSH", src=rm, mode=2 * mem, off=off)
        return pack(("INC", "DEC")[ext], rm, size=size, mode=mem, off=off)
    if op in (0x81, 0x83, 0xC7, 0xF7, 0xC1):
        if op in (0x81, 0x83):
            kind = {0: "PLUS", 1: "BOR", 4: "BAND", 5: "MINUS", 7: "CMP"}[ext]
        else:
            kind = {0xC7: "MOV", 0xF7: "TEST", 0xC1: "SHL" if ext == 4 else "SHR"}[op]
        return pack(kind, rm, size=size, mode=mem | 4, off=off, imm=num(b[i:]))
    raise ValueError(f"unhandled firmware instruction at {ip:x}: {b.hex()}")
