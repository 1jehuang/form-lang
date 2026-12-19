# Propose RVBuild witnesses from E alone. Only instruction words are packed.
function rvDBytes(v,    i,s) {
    for (i=0; i<8; i++) s = s " " oct(v[i])
    return s
}
function rvDExt(v,n,    i) {
    for (i=n; i<8; i++) v[i] = (v[n-1]>=128 ? 255 : 0)
}
function rvDigits(cursor,limit,phys,prefix,    d,base,w,k,i,n,v,m,t,raw,p,old,z,args,rhs,step,carry,op,name) {
    digitTerms = ""
    d = oct(phys)
    base = phys*128
    # k: 0 seed, 1 optional ADDIW, 2 optional ADDI, 3 shift only.
    k = 0
    step = 0
    while (cursor+4<=limit) {
        w = 0
        raw = "(x4"
        for (i=0; i<4; i++) {
            w += E[cursor+i] * (256^i)
            raw = raw " " oct(E[cursor+i])
        }
        raw = raw ")"
        if (!k && w%4096 == base+55) {
            n = int(w/4096)
            rhs = "rvSeedU " d " " rvLegal(phys) " " oct(n%256) " " oct(int(n/256)%256) " " oct(int(n/65536))
            v[0] = 0
            v[1] = (n%16)*16
            v[2] = E[cursor+2]+0
            v[3] = E[cursor+3]+0
            rvDExt(v,4)
            k = 1
        } else if (k && w == base+12587027) {
            for (i=7; i>=2; i--) v[i] = (v[i-1]%16)*16 + int(v[i-2]/16)
            v[1] = (v[0]%16)*16
            v[0] = 0
            rhs = "rvGrowS " d " " p " " old
            args = "(rvShift" t ")"
            k = 2
        } else if (k!=3 && w%1048576 == base+(k==1 ? 27 : 19)) {
            n = int(w/1048576)
            m[0] = n%256
            m[1] = int(n/256)
            args = " " oct(m[0]) " " oct(m[1])
            if (n>=2048) m[1] += 240
            rvDExt(m,2)
            if (!k) {
                rhs = "rvSeedI " d " " rvLegal(phys) args
                for (i=0; i<8; i++) v[i] = m[i]
            } else {
                op = (k==1 ? "W" : "I")
                rhs = "rvGrow" op " " d " " p " " old args
                args = (k==1 ? "(rvPlusW" : "(rvPlus") t rvDBytes(m) ")"
                carry = 0
                for (i=0; i<8; i++) {
                    carry += v[i]+m[i]
                    v[i] = carry%256
                    carry = int(carry/256)
                }
                if (k==1) rvDExt(v,4)
            }
            k = 3
        } else break
        t = rvDBytes(v)
        z = "(x8" t ")"
        if (step) {
            rhs = rhs " " z " " digitProof " " args
            p = "(xJoin " p " " raw ")"
        } else {
            p = raw
            base += phys*32768
        }
        name = prefix "s" step
        digitTerms = digitTerms "theorem " name " : RVBuild " d " " p " " z " := " rhs "\n"
        digitProof = name
        old = z
        step++
        cursor += 4
    }
    if (!step) reject("expected RV literal seed at byte " cursor)
    return cursor
}
