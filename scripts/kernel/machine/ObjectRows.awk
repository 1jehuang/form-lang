# Run last, after ObjectQuote and ObjectBridge. No source text, inferred
# theorem or return value is an input to the proposed source edge proofs.
function srEdge(i,    k,x,y,z,r,h,f,p,u,m,w,s,addr,call,align,scale) {
    k = op[i]; r = "leafIndex" i
    h = " (eq_refl yes)"
    if (k != 5 && k != 7) x = srNat(a[i])
    if ((k >= 1 && k <= 4) || k >= 8) y = srNat(b[i])
    s = ""
    if (k == 0) {
        f = "Literal"; p = "(bcost (li " x " zero)) " x " " srBits(i) h
    } else if (k == 1 || k == 2) {
        f = k == 1 ? "Add" : "Sub"; z = srNat(c[i])
        u = " " x " " y " " z
        p = "(bcost (i" tolower(f) u "))" u h h h
    } else if (k == 5) {
        f = "Fence"; p = "(bcost fence)"
    } else if (k == 6) {
        f = "Branch"; p = "brC " x " leafIndex" tgt[i] h
    } else if (k == 7) {
        f = "Jump"; p = "brC leafIndex" tgt[i]
    } else {
        m = k == 3 || k == 8
        w = k < 8 ? 8 : 2^c[i]; scale = k < 8 ? "oEight" : "oOne"
        f = (m ? "Load" : "Store") w
        addr = m ? y : x
        u = (m ? "ld" : "st") (k < 8 ? "" : "w b" w)
        p = "(bcost (" u " " x " " y ")) " (m ? x : y) " " addr h h
        srNeed[i] = "forall (s : ProgState), leafReach leafSource start " r " s -> permit s " oct(w) " " scale " " addr
        s = " (allow" i " s live)"
        if (k >= 8) align = "(neq (lowK " srNat(c[i]) " (prRead s " addr ")) nz)"
    }
    call = "sys" f " leafPC leafByte leafLit leafCode permit " r " s certWire" i " " p " leafSite" i s
    if (align) call = "leafAlign permit " r " s " align " (" call ")"
    return call
}
END {
    if (bad) exit 1
    if (bridge !~ /^\// || !rows) reject("missing object quotation")
    srFile = bridge "/object-sites.part"
    print "theorem leafWire (P : XTape -> Prop) (h : P certData0) : P (mvRows @image) := h" > srFile
    for (i=0; i<rows; i++) {
        srProof[i] = "(fun (s : ProgState) (live : leafReach leafSource start leafIndex" i " s) =>\n      " srEdge(i) ")"
    }
    srEnd = "(add i leafIndex" rows ")"
    srMiss = "fun (s : ProgState) (live : leafReach leafSource start " srEnd " s) => sysFault leafPC leafByte leafLit leafCode permit " srEnd " s"
    srTable(srFile,"leafSource","permit","SysPermit","leafSafe","leafRows","leafAt",
        "SysRows leafPC leafByte leafLit leafCode permit leafSource",srMiss)
    close(srFile)
}
