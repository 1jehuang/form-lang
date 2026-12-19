# Canonical no-fixup envelope from bootstrap/elf64.form. LC_ALL=C.
# Compare expected fields bytewise, never decode untrusted 64-bit words.
function oflLE(value, width) {
    while (width-- > 0) {
        if (!(oflPos in E) || E[oflPos] != value % 256)
            reject("invalid ELF byte at " oflPos)
        value = int(value / 256)
        oflPos++
    }
}

function oflString(s,    i) {
    for (i = 1; i <= length(s); i++) {
        if (!(oflPos in E) || sprintf("%c", E[oflPos]) != substr(s, i, 1))
            reject("invalid ELF string at " oflPos)
        oflPos++
    }
    oflLE(0, 1)
}

function oflSection(label, kind, flags, offset, size, link, info, align, entry) {
    oflLE(label, 4); oflLE(kind, 4); oflLE(flags, 8); oflLE(0, 8)
    oflLE(offset, 8); oflLE(size, 8); oflLE(link, 4); oflLE(info, 4)
    oflLE(align, 8); oflLE(entry, 8)
}

function objectFile(name,    n, size, sym, str, names, sh, p) {
    n = length(name)
    if (n > 255 || name !~ /^[A-Za-z_][A-Za-z_0-9]*$/)
        reject("invalid object symbol")
    if (en < 736 || en > 1500984 || en % 8)
        reject("invalid object length")

    # The eight section headers end the file. Read only the low 24 bits
    # of .text sh_size here and compare all eight bytes below.
    p = en - 512 + 64 + 32
    size = E[p] + 256 * E[p+1] + 65536 * E[p+2]
    if (size < 1 || size > 1500000)
        reject("invalid text length")
    sym = 64 + 8 * int((size + 7) / 8)
    str = sym + 72
    names = str + n + 2
    sh = 8 * int((names + 76 + 7) / 8)
    if (en != sh + 512)
        reject("inconsistent object layout")

    oflPos = 0
    oflLE(127, 1); oflLE(69, 1); oflLE(76, 1); oflLE(70, 1)
    oflLE(2, 1); oflLE(1, 1); oflLE(1, 1); oflLE(0, 9)
    oflLE(1, 2); oflLE(62, 2); oflLE(1, 4); oflLE(0, 16)
    oflLE(sh, 8); oflLE(0, 4); oflLE(64, 2); oflLE(0, 4)
    oflLE(64, 2); oflLE(8, 2); oflLE(6, 2)
    oflPos += size
    oflLE(0, sym - oflPos)

    # Null, local section, global function.
    oflLE(0, 24)
    oflLE(0, 4); oflLE(3, 2); oflLE(1, 2); oflLE(0, 16)
    oflLE(1, 4); oflLE(18, 2); oflLE(1, 2); oflLE(0, 8); oflLE(size, 8)
    oflString(""); oflString(name)
    oflString(""); oflString(".text"); oflString("__ex_table")
    oflString(".rela__ex_table"); oflString(".symtab"); oflString(".strtab")
    oflString(".shstrtab"); oflString(".note.GNU-stack")
    oflLE(0, sh - oflPos)

    oflLE(0, 64)
    oflSection(1, 1, 6, 64, size, 0, 0, 16, 0)
    oflSection(7, 1, 2, sym, 0, 0, 0, 4, 12)
    oflSection(18, 4, 64, sym, 0, 4, 2, 8, 24)
    oflSection(34, 2, 0, sym, 72, 5, 2, 8, 24)
    oflSection(42, 3, 0, str, n + 2, 0, 0, 1, 0)
    oflSection(50, 3, 0, names, 76, 0, 0, 1, 0)
    oflSection(60, 1, 0, sh, 0, 0, 0, 1, 0)
    return size
}
