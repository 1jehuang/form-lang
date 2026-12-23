# Load after ObjectQuote. All source terms use validated indices, fixed names
# and closed byte constructors. Form checks the proposed witnesses against Leaf.
function brCode(i) { return i == rows ? "vNil" : (i ? "leafCode" i : "leafCode") }
function brPC(i) { return i < 256 ? "(oShort " oct(i) ")" : le(i) }
function brRow(i,    j,k,x,y,z,name,u,v,d,s,w,scale,r,t,back,n,lim,word) {
    j = i+1; k = op[i]; x = a[i]; y = b[i]; z = c[i]
    if (k != 5 && k != 7) {
        u = " " oct(x)
        v = u " " val(x) " " dst(x) " certU" x
    }
    if (!k) {
        name = "Literal"; w = tape(S,32*i+16,8)
        u = u " " w; s = v " " w; d = u " (oWord" args(S,32*i+16,8) ")"
    } else if (k <= 2) {
        name = k == 1 ? "Add" : "Sub"
        d = u = u " " oct(y) " " oct(z)
        s = u " " val(x) " " val(y) " " val(z) " " dst(x) " " dst(y) " " dst(z) " certU" x " certU" y " certU" z
    } else if (k == 5) name = "Fence"
    else if (k == 6 || k == 7) {
        name = k == 6 ? "Branch" : "Jump"
        t = tgt[i]; back = t < i; n = back ? i-t : t-i
        lim = "(OWithin_fits " le(t) " " le(rows-t) " certN " low(t) " " low(rows-t) " " plus(t,rows-t) ")"
        word = args(E,pos[j]-4,4)
        d = u " " oct(back) " " le(n) " " le(t) " (VTarget_" (back ? "back" : "forward") " certN " brPC(i) " " le(n) " " le(t) " " low(n) " " lim " " plus(back?t:i,n) ")"
        s = v " " le(t) word " " lim " (oPlus32" oqDigits(pos[j]-64,4) word ")"
        u = u " " le(t)
    } else {
        name = k == 3 || k == 8 ? "Load" : "Store"
        w = oct(k < 8 ? 8 : 2^z); scale = k < 8 ? "oEight" : "oOne"
        r = k < 8 ? "word" : (z == 0 ? "byte" : (z == 1 ? "half" : "dword"))
        d = (k < 8 ? " b03 b04 " : " b08 b09 ") oct(z) " " w " " scale " OWidth_" r u " " oct(y)
        u = " " w " " scale u " " oct(y)
        s = u " " val(x) " " val(y) " " dst(x) " " dst(y) " certU" x " certU" y
    }
    brAct[i] = name == "Fence" ? "vFence" : "(v" name u ")"
    brSite[i] = brPC(i) " " brPC(j) " certWire" i " " brAct[i]
    brDec[i] = "(VDecode_" tolower(name) " certN " brPC(i) d ")"
    brSim[i] = "(v" name "Sim " prefix " (certLab " brPC(j) ")" s ")"
    print "def " brCode(i) " : VCode := vCons " brSite[i] " " brCode(j) > brT
}
function brFinish(    x,y,k,u,out,p,h) {
    x = res[0]; y = res[1]; k = !spill && x >= 6 ? 0 : rc
    u = (k ? " " oct(home[x]) : "") (k == 2 ? " " oct(home[y]) : "")
    out = spill ? (rc ? "orKeep" : "oDrop") : "ogHide"
    p = "(" (spill ? "orPlan" : "ogPlan") k u ")"
    h = "OLeave_" (spill ? "stack" : "direct") (k < rc ? "AX" : k) " certF certG"
    if (rc) {
        h = h " " oct(x) (rc == 2 ? " " oct(y) : "") u " certH" x
        if (rc == 2) h = h " certH" y
        if (!spill && k) h = h " OArg_p" x (rc == 2 ? " OArg_p" y : "")
    }
    seg = "certText" rows
    print "  VTable_finish " prefix " certR certEnd " seg " " out " " p " (" h ") " extent(pos[rows],size+64-pos[rows]) > brT
}
function brTable(    i,j,h,tail,params) {
    print "import Leaf" > brT
    if (!rows) print "def leafCode : VCode := vNil" > brT
    for (i=rows-1;i>=0;i--) brRow(i)
    params = "(i j w : XTape) (q : VAction)"
    for (i=0;i<rows;i++) {
        tail = brCode(i+1)
        h = "fun (P : VCode) (here : P " brSite[i] ") (more : forall " params ", " tail " i j w q -> P i j w q) => here"
        if (i) h = "leafLift" i " " brSite[i] " (" h ")"
        print "theorem leafSite" i " : leafCode " brSite[i] " := " h > brT
        if (i+1 < rows) {
            h = "fun (P : VCode) (here : P " brSite[i] ") (more : forall (a b c : XTape) (v : VAction), " tail " a b c v -> P a b c v) => more i j w q hit"
            if (i) h = "leafLift" i " i j w q (" h ")"
            print "theorem leafLift" (i+1) " " params " (hit : " tail " i j w q) : leafCode i j w q := " h > brT
        }
    }
    for (i=rows;i>=0;i--) {
        print "theorem leafTable" (i ? i : "") " : VTable " prefix " certR " brPC(i) " certEnd certData" i " certText" i " certSheet" i " " (i ? brCode(i) : "leafCode") " :=" > brT
        if (i == rows) { brFinish(); continue }
        j=i+1; seg="certBlock" i
        print "  VTable_row " prefix " certR " brPC(i) " " brPC(j) " certEnd certWire" i " " seg " certData" j " certText" j " certPlan" i " certSheet" j " " brAct[i] " " brCode(j) > brT
        print "    " plus(i,1) " " brDec[i] " " extent(pos[i],pos[j]-pos[i]) > brT
        print "    " brSim[i] " leafTable" j > brT
    }
    print "theorem leafProgram : VProgram certN (oShort b00) certData0 leafCode :=" > brT
    print "  vProgram " prefix " certR (oShort b00) certEnd certData0 certText0 certSheet0 leafCode leafTable" > brT
    close(brT)
}
function brBill(    x,i,d,p,src,ent,body,call) {
    x = number64(arena)
    for (i=16;i>=2;i-=2) d = d " b" substr(x,i,2)
    seg = "certEntry"
    p = (spill ? "(oeSpillPlan" : "(oeDirectPlan") " certBase)"
    src = (spill ? "OEntry_stack" : "OEntry_direct") " certBase word"
    plan = "p"
    ent = bind("Enter","oId","oDrop",(spill ? "oeSpill" : "oeDirect") " certBase word")
    body = prefix " certR (oShort b00) certEnd certData0 certText0 certSheet0"
    call = prefix " certBase certR certEnd certEntry p certSheet0 leafCode"
    print "import ProgramSysVLeafTable\nimport ProgramSysVBill" > brB
    print "theorem leafBilled : VBCharged " prefix " certBase certR certEnd certEntry " p " certSheet0 leafCode :=" > brB
    print "  let p := " p ";\n  let word := oWord" d ";\n  let src := " src ";" > brB
    print "  let width := " extent(64,pos[0]-64) ";" > brB
    print "  let checked := oConsChecked " mode " (oShort b00) certEntry oId oDrop p certSheet0" > brB
    print "    " ent " oBodyView (oSuffixChecked " body " certProof0);" > brB
    print "  let run := vVerified " call > brB
    print "    (vEntry " mode " certBase p src) (vGuard " mode " certBase p src) width" > brB
    print "    (vWholeMap " prefix " certEntry p certSheet0 leafCode (vMap " body " leafCode leafTable))" > brB
    print "    (vWholeLast " prefix " certR certEnd certEntry p certSheet0 (vLast " body " leafCode leafTable))" > brB
    print "    (oFromEntry " mode " certEntry p certSheet0 checked);" > brB
    print "  vbCall " call " (vpCall " call " width run)" > brB
    call = prefix " certBase certR certEnd certEntry " p " certSheet0 leafCode"
    print "theorem leafPhysical : SysPhysical " call " := sysPhysical " call " leafBilled" > brB
    close(brB)
}
END {
    if (bad) exit 1
    if (bridge !~ /^\//) reject("absolute bridge directory required")
    brT = bridge "/ProgramSysVLeafTable.form"
    brB = bridge "/ProgramSysVLeafBill.form"
    brTable()
    brBill()
}
