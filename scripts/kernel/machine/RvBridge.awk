# Load last after RvQuote. Range0, its labels, row bodies, chunks and
# decoded operations are the very ones checked for the ordinary ELF.
function rlArgs(i) {
    return le(i) " " le(pos[i]-origin) " " le(pos[i+1]-origin) " row" i " code" i " run" i
}
function rlSites(    i,j,site,params,h) {
    params="(i p q w b : XTape) (u : RVAction)"
    for (i=0;i<rows;i++) {
        j=i+1; site=rlArgs(i)
        h="fun (Z : RVSheet) (head : Z " site ") (tail : forall (a d e x y : XTape) (v : RVAction), book" j " rvNil a d e x y v -> Z a d e x y v) => "
        print "theorem rlHead" i " : rlSheet " site " :=" > rs
        print "  " (i ? "rlLift" i " " site " " : "") "(" h "head)" > rs
        if (j<rows) {
            print "theorem rlLift" j " " params " (h : book" j " rvNil i p q w b u) : rlSheet i p q w b u :=" > rs
            print "  " (i ? "rlLift" i " i p q w b u " : "") "(" h "tail i p q w b u h)" > rs
        }
    }
}
function rlProof(i,    k,s,addr) {
    k=op[i]
    if (!(k in rlName)) reject("unsupported scalar instruction")
    s="(prRV_" rlName[k] " rlReg leafLit rlLab rlValid rlWord access leafIndex" i " s"
    if (k==0) s=s " " srNat(a[i]) " holds_yes " srBits(i) " holds_yes"
    if (k==1 || k==2) s=s " " srNat(a[i]) " " srNat(b[i]) " " srNat(c[i]) " holds_yes holds_yes holds_yes"
    if (k==3 || k==4) {
        addr=srNat(k==3 ? b[i] : a[i])
        srNeed[i]="forall (s : ProgState), leafReach rlProgram start leafIndex" i " s -> access s (prRead s " addr ")"
        s=s " " srNat(a[i]) " " srNat(b[i]) " holds_yes holds_yes (allow" i " s live)"
    }
    if (k==6) s=s " " srNat(a[i]) " leafIndex" tgt[i] " holds_yes"
    if (k==7) s=s " leafIndex" tgt[i]
    return s ")"
}
function rlIntro(indexExpr) {
    return "fun (s : ProgState) (live : leafReach rlProgram start " indexExpr " s) (T : Prop) (at : rlPick rlProgram access " indexExpr " s T) (stop : Eq ProgStep (prStep rlProgram " indexExpr " s) prStuck -> T) =>"
}
END {
    if (bad) exit 1
    if (bridge !~ /^\// || !rows || cut[0]!=rows) reject("expected one nonempty checked range and absolute bridge directory")
    rlName[0]="literal"; rlName[1]="addRow"; rlName[2]="subRow"; rlName[3]="loadRow"; rlName[4]="storeRow"
    rlName[5]="fenceRow"; rlName[6]="branchRow"; rlName[7]="jumpRow"
    rs=bridge "/rv-sites.part"
    rlSites()
    for (i=0;i<rows;i++) srProof[i]="(" rlIntro("leafIndex" i) "\n      at " le(i) " row" i " code" i " run" i " rlHead" i " " rlProof(i) ")"
    tail=rlIntro("(add i leafIndex" rows ")") " stop (eq_refl prStuck)"
    srTable(rs,"rlProgram","access","ProgState -> N -> Prop","rlSafe","rlTable","rlAt",
        "PrRVTable rlReg leafLit rlLab rlValid rlWord access rlSheet rlProgram",tail)
    close(rs)
}
