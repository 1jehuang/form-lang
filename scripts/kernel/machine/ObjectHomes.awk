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
function ohAllocate(    pool,i,v,s,n,r) {
    n = 0
    for (v in used) n++
    spill = (n > 12 ? 1 : 0)
    if (E[64] != (spill ? 49 : 83)) reject("wrong prologue mode")
    if (spill) {
        for (v in used) home[v] = (152 + 8*v) % 256
        return
    }
    # One-based slots: ABI arguments, then virtual registers 16..21.
    split("7 6 2 1 8 9 0 10 11 3 5 12", pool, " ")
    r = res[0]
    if (rc == 1 && r >= 6) {
        home[r] = 0
        delete pool[7]
        if (r >= 16 && r <= 21) {
            pool[7] = pool[r-9]
            delete pool[r-9]
        }
    }
    for (i = 1; i <= 12; i++) {
        v = (i <= 6 ? i-1 : i+9)
        if ((v in used) && (i in pool)) {
            home[v] = pool[i]+0
            delete pool[i]
        }
    }
    s = 1
    for (v = 6; v <= 26; v++) {
        if (!(v in used) || (v in home)) continue
        while (s <= 12 && !(s in pool)) s++
        if (s > 12) reject("exhausted direct homes")
        home[v] = pool[s++]+0
    }
    for (v in used) inverse[home[v]] = v+0
}
function ohLength(i,    k,w) {
    k = op[i]
    w = c[i]
    if (k == 0) return spill ? 14 : 10
    if (k == 1) return spill ? 12 : 4 + (home[b[i]] == 5)
    if (k == 2) return spill ? 18 : 16
    if (k == 5) return 3
    if (k == 6) return spill ? 11 : 9
    if (k == 7) return 5
    if (k == 3 || k == 4) return spill ? 15 : 7
    if (k == 8) return (spill ? 14 : 7) + (w < 2)
    return (spill ? 14 : 7) + (w == 1)
}
function objectHomes(size,returns,    i,parts,tail) {
    if (sn <= 0 || sn % 32 || sn > 4194304) reject("invalid ISA length")
    if (size <= 0 || size > 1500000 || en < 64+size) reject("invalid text length")
    for (i in used) delete used[i]
    for (i in home) delete home[i]
    for (i in inverse) delete inverse[i]
    for (i in tgt) delete tgt[i]
    for (i = sn/32; i < rows; i++) {
        delete op[i]; delete a[i]; delete b[i]; delete c[i]; delete pos[i+1]
    }
    rows = sn/32
    for (i = 0; i < rows; i++) ohRow(i)
    res[0] = res[1] = rc = 0
    if (returns != "void") {
        if (returns !~ /^[0-9]+(,[0-9]+)?$/) reject("invalid return list")
        rc = split(returns, parts, ",")
        for (i = 0; i < rc; i++) {
            res[i] = parts[i+1]+0
            if (!(res[i] in used) || (rc == 2 && res[i] > 5)) reject("invalid result register")
        }
        if (rc == 2 && res[0] == res[1]) reject("duplicate result")
    }
    ohAllocate()
    pos[0] = 64 + (spill ? 46 : 20)
    for (i = 0; i < rows; i++) pos[i+1] = pos[i] + ohLength(i)
    tail = (spill ? 5 + 4*rc : 11 + (res[0] < 6 ? 3*rc : 0))
    if (pos[rows] + tail != 64 + size) reject("row and return lengths disagree with text")
}
