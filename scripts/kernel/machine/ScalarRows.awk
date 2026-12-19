# Trusted normalization only. The caller checks bytes and branch fixups.
# All nonliteral cells are bounded by the maximum row count.
function ohCell(p,    j,n) {
    n = 0
    for (j = 7; j >= 0; j--) {
        n = n * 256 + S[p+j]
        if (n > 131072) reject("oversized ISA field")
    }
    return n
}
function ohUse(v) {
    if (v > 26) reject("invalid ISA register")
    used[v] = 1
}
function ohRow(i,    p,k,x,y,z,sign,dist) {
    p = 32*i
    op[i] = k = ohCell(p)
    a[i] = x = ohCell(p+8)
    b[i] = y = (k == 0 ? 0 : ohCell(p+16))
    c[i] = z = ohCell(p+24)
    if (k > 9) reject("invalid opcode")
    if (k == 5 && (x || y)) reject("invalid fence")
    if (k != 5 && k != 7) ohUse(x)
    if ((k >= 1 && k <= 4) || k >= 8) ohUse(y)
    if (k == 1 || k == 2) ohUse(z)
    else if (k >= 8) {
        if (z > 2) reject("invalid width")
    } else if (k != 6 && z) reject("nonzero padding")
    if (k == 6 || k == 7) {
        sign = (k == 6 ? y : x)
        dist = (k == 6 ? z : y)
        if (sign > 1 || (sign && !dist)) reject("invalid branch sign")
        tgt[i] = i + (sign ? -dist : dist)
        if (tgt[i] < 0 || tgt[i] > rows) reject("branch outside body")
    }
}

function oct(n) {
    if (n != int(n) || n < 0 || n > 255) reject("octet out of bounds")
    return sprintf("b%02x", n)
}
function oqDigits(n, w,    j,s) {
    for (j = 0; j < w; j++) {
        s = s " " oct(n % 256)
        n = int(n / 256)
    }
    if (n) reject("oversized field")
    return s
}
function le(n) { return "(x4" oqDigits(n,4) ")" }
function low(n) { return "(oCompact" oqDigits(n,3) ")" }
function plus(x,y) { return "(oPlus32" oqDigits(x,4) oqDigits(y,4) ")" }
function args(A,i,n,    j,s) {
    for (j = i; j < i+n; j++) {
        if (!(j in A)) reject("missing byte")
        s = s " " oct(A[j])
    }
    return s
}
function tape(A,i,n) {
    if (n <= 0 || n > 64) reject("invalid block size")
    if (n <= 10) return "(x" n args(A,i,n) ")"
    return "(xJoin (x8" args(A,i,8) ") " tape(A,i+8,n-8) ")"
}
function table(A,    i,s) {
    s = "(oTable"
    for (i = 0; i < 32; i++) s = s " " oct((i in A) ? A[i] : 255)
    return s ")"
}
function page(n,k,scale,origin,    i,A,s) {
    if (k < 5) {
        for (i = 0; i < 32 && n+i <= rows; i++) A[i] = int((pos[n+i]-origin)/scale) % 256
        return "(oPage " table(A) ")"
    }
    s = page(n,k-1,scale,origin)
    if (n+2^k > rows) return s
    return "(oSplit" k " " s " " page(n+2^k,k-1,scale,origin) ")"
}
