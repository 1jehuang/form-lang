# Trusted quotation of the scalar ELF envelope in bootstrap/compile.form.
# Caller supplies contiguous od bytes E[0..en-1] and checks ISA length separately.
function rvEWord(i) {
    i *= 4
    return E[i] + 256 * (E[i+1] + 256 * (E[i+2] + 256 * E[i+3]))
}

function rvEnvelope(template,    words, prefix, i, j, p, w) {
    words = en / 4 - 5120
    if (en % 4 || words < 1 || words > 241664)
        reject("invalid scalar ELF size")
    if (rvEWord(5120 + words - 1) != 115)
        reject("missing terminal ECALL")
    if (length(template) != 2320 || template ~ /[^0-9a-f]/)
        reject("invalid resource 997")

    # Resource words are high digit first: header, entry, trap.
    p = 0
    for (i = 1; i <= 2320; i += 8) {
        if (p == 30) p = 1024
        if (p == 1084) p = 1536
        w = 0
        for (j = i; j < i + 8; j++)
            w = 16 * w + index("0123456789abcdef", substr(template, j, 1)) - 1
        prefix[p++] = w
    }
    prefix[24] = prefix[26] = en - 4096
    prefix[2050] = 536872961
    prefix[2052] = 536871119
    prefix[3072] = 536873985
    for (i = 3074; i < 3200; i += 2)
        prefix[i] = 545784007 + (i - 3074) / 2 * 524288
    for (i = 4096; i < 5120; i += 2)
        prefix[i] = 537133255 + (i - 4096) / 2 * 1024
    prefix[4112] = 67109063

    # Unassigned words, including upper page-table halves, must be zero.
    for (i = 0; i < 5120; i++)
        if (rvEWord(i) != prefix[i] + 0)
            reject("scalar ELF mismatch at word " i)
    return words
}
