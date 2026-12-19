# Literal quotation for the native ObjectProduct gate: no object,
# identifier, or source token can supply a declaration, only closed octets.
# The trusted file reader is ObjectFile; ObjectHomes picks WITNESSES. Form
# independently checks every selected home and operand against the raw ISA.
function reject(why) {
    bad = 1
    print "object input: " why > "/dev/stderr"
    exit 1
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
function extent(i,n) {
    return "(OExtent_span " le(i-64) " " seg " " le(i+n-64) " " oct(n) " oSize" n " " plus(i-64,n) ")"
}
function table(A,    i,s) {
    s = "(oTable"
    for (i = 0; i < 32; i++) s = s " " oct((i in A) ? A[i] : 255)
    return s ")"
}
function page(n,k,scale,    i,A,s) {
    if (k < 5) {
        for (i = 0; i < 32 && n+i <= rows; i++) A[i] = int((pos[n+i]-64)/scale) % 256
        return "(oPage " table(A) ")"
    }
    s = page(n,k-1,scale)
    if (n+2^k > rows) return s
    return "(oSplit" k " " s " " page(n+2^k,k-1,scale) ")"
}
function val(i) { return (spill ? "(oSlot " : "(oReg ") oct(home[i]) ")" }
function dst(i) { return (spill ? "(oToSlot " : "(oToReg ") oct(home[i]) ")" }
function maps(    i,v,x,r,h,A,g,pin) {
    print "import ObjectProduct"
    print "def certF : OMap := " table(home)
    if (spill) {
        for (i in used) A[home[i]/8] = i+0
        g = "fun (v : XByte) => " table(A) " (oHigh v)"
    } else g = table(inverse)
    print "def certG : OMap := " g
    print "def certLab : OLayout := oLabel " page(0,17,1) " " page(0,17,256) " " page(0,17,65536)
    print "def certN : XTape := " le(rows)
    print "def certR : XTape := (x3 " oct(rc) " " oct(res[0]) " " oct(res[1]) ")"
    print "def certEnd : XTape := " le(size)
    for (i = 0; i < 27; i++) if (i in used) {
        v = oct(i); r = home[i]; x = oct(r)
        h = "certF certG " v " " x
        print "theorem certH" i " : " (spill ? "OSHome " : "ODHome ") h " :="
        print "  " (spill ? "oStackHome " : "oDirectHome ") h " (oAt " h " (oRefl " x ") (oRefl " v "))"
        if (spill) print "    oSlot" i
        else {
            pin = i < 6 ? "(OPin_arg " v " " x " OArg_p" i ")" : "(OPin_p" i " " x ")"
            print "    oReg" r " " pin
        }
        print "theorem certU" i " : OOperand " mode " certF certG " v " " val(i) " " dst(i) " :="
        print "  " (spill ? "OOperand_slot " : "OOperand_reg ") h " certH" i
    }
}
function bind(family,inp,out,proof,    d,lift) {
    d = family == "Flow" ? "OFlow" : (spill ? "OS" : "OD") family
    lift = "OCpu_use" substr(d,2)
    if (family == "Flow") lift = "(" lift " " mode ")"
    return "(oInclude " d " (OCpu " mode ") " lift " " seg " " inp " " out " " plan " (" proof "))"
}
function oqEntry(    i,n,d,s,x,h,p) {
    x = number64(arena)
    for (i = 16; i >= 2; i -= 2) d = d " b" substr(x,i,2)
    print "def certBase : XTape := (x8" d ")"
    n = pos[0]-64
    seg = "certEntry"
    print "def " seg " : XTape := " tape(E,64,n)
    plan = (spill ? "(oeSpillPlan" : "(oeDirectPlan") " certBase)"
    h = " certBase (oWord" d ")"
    s = (spill ? "OEntry_stack" : "OEntry_direct") h
    p = (spill ? "oeSpill" : "oeDirect") h
    print "theorem objectLinked : OProduct " mode " certN certBase certR certEnd certData0 (xJoin certEntry certText0) :="
    print "  oLinked " prefix " certBase certR certEnd certData0 certEntry certText0 " plan " certSheet0"
    print "    (" s ") " low(rows) " " extent(64,n)
    print "    " bind("Enter","oId","oDrop",p) " certProof0"
}
function leave(    i,j,x,y,k,m,n,u,v,suffix,out,view,read,proof) {
    i = rows; j = pos[i]; n = size+64-j
    x = res[0]; y = res[1]
    k = (!spill && x >= 6) ? 0 : rc
    seg = "certText" i
    print "def " seg " : XTape := " tape(E,j,n)
    print "def certData" i " : XTape := xEmpty"
    u = (k ? " " oct(home[x]) : "") (k == 2 ? " " oct(home[y]) : "")
    v = (!spill && k ? " oReg" home[x] : "") (!spill && k == 2 ? " oReg" home[y] : "")
    proof = (spill ? "orReturn" : "ogReturn") k u v
    plan = "(" (spill ? "orPlan" : "ogPlan") k u ")"
    out = spill ? (rc ? "orKeep" : "oDrop") : "ogHide"
    view = spill ? (rc ? "oSlotView" : "oBodyView") : "oRegView"
    suffix = (spill ? "stack" : "direct") (k < rc ? "AX" : k)
    read = "OLeave_" suffix " certF certG"
    if (rc) {
        read = read " " oct(x) (rc == 2 ? " " oct(y) : "") u " certH" x
        if (rc == 2) read = read " certH" y
        if (!spill && k) read = read " OArg_p" x (rc == 2 ? " OArg_p" y : "")
    }
    print "def certSheet" i " : OSheet := oCons (certLab certN) " seg " oDrop " out " " plan " oNil"
    print "theorem certProof" i " : OSuffix " prefix " certR certN certEnd xEmpty " seg " certSheet" i " :="
    print "  OSuffix_finish " prefix " certR certEnd " seg " " out " " plan
    print "    (" read ") " extent(j,n)
    print "    " bind("Return","oDrop",out,proof) " " view
}
function relocation(i,ctx,    t,j,x,d,z,sign,step,lim,fixup,word,caseName) {
    t = tgt[i]; j = pos[i+1]
    sign = t < i
    z = sign ? i-t : t-i
    word = args(E,j-4,4)
    step = plus(sign?t:i,z)
    lim = "(OWithin_fits " le(t) " " le(rows-t) " certN " low(t) " " low(rows-t) " " plus(t,rows-t) ")"
    # The CPU operand comes from the candidate bytes. Form checks that
    # next + operand is the label attached to the declared target row.
    fixup = "(oPlus32" oqDigits(j-64,4) word ")"
    caseName = sign ? "back" : "forward"
    return oct(sign) " " le(z) " (xS32" word ") (ODelta_" caseName " " ctx " " le(z) " " le(t) word " " low(z) " " lim " " step " " fixup ")"
}
function row(i,    j,k,n,x,y,z,X,Y,Z,w,width,m,opname,src,h,unit,p,loc,stmt,scale,recipe) {
    k = op[i]; j = i+1; n = pos[j]-pos[i]
    x = a[i]; y = b[i]; z = c[i]
    if (k != 5 && k != 7) X = oct(home[x])
    if ((k >= 1 && k <= 4) || k >= 8) Y = oct(home[y])
    loc = "certLab certN " le(i) " (certLab " le(j) ")"
    stmt = " " mode " certF certG " loc
    seg = "certBlock" i
    print "def certWire" i " : XTape := " tape(S,32*i,32)
    print "def " seg " : XTape := " tape(E,pos[i],n)
    if (k == 0) {
        w = tape(S,i*32+16,8); width = "(oWord" args(S,i*32+16,8) ")"
        p = "oConst " dst(x) " " w
        src = "literal" stmt " " oct(x) " " val(x) " " dst(x) " certU" x " " w " " width
        h = (spill ? "oaConst " : "odConst ") X " " w (spill ? " " : " oReg" home[x] " ") width
        unit = "Math"
    } else if (k == 1 || k == 2) {
        Z = oct(home[z]); opname = k == 1 ? "Add" : "Sub"
        p = "o" opname " " dst(x) " " val(y) " " val(z)
        src = tolower(opname) stmt " " oct(x) " " oct(y) " " oct(z) " " val(x) " " val(y) " " val(z)
        src = src " " dst(x) " " dst(y) " " dst(z) " certU" x " certU" y " certU" z
        h = (spill ? "oa" : "od") opname " " X " " Y " " Z
        if (!spill) {
            if (k == 1) h = h (home[y] == 5 ? " b40 (x1 b00)" : " b00 xEmpty")
            h = h " oReg" home[x] (k == 1 ? " oBase" : " oReg") home[y] " oReg" home[z]
        }
        unit = "Math"
    } else if (k == 5) {
        p = "oDrop"; src = "fence" stmt; h = "ocFence"; unit = "Flow"
    } else if (k == 6 || k == 7) {
        w = args(E,pos[j]-4,4)
        if (k == 6) {
            p = "oBranch " val(x) " (xS32" w ")"
            src = "branch" stmt " " oct(x) " " val(x) " " dst(x) " certU" x
            h = (spill ? "ocSpill " : "ocReg ") X w (spill ? "" : " oReg" home[x])
            unit = "Test"
        } else {
            p = "oJump (xS32" w ")"; src = "jump" stmt; h = "ocJump" w; unit = "Flow"
        }
        src = src " " relocation(i,loc)
    } else {
        m = k == 3 || k == 8
        width = k < 8 ? 8 : 2^z
        scale = k < 8 ? "oEight" : "oOne"
        opname = m ? "Load" : "Store"
        p = "o" opname " " oct(width) " " scale " " (m ? dst(x) : val(x)) " " val(y)
        recipe = k < 8 ? "word" : (z == 0 ? "byte" : (z == 1 ? "half" : "dword"))
        src = tolower(opname) stmt (k < 8 ? " b03 b04 " : " b08 b09 ") oct(z) " " oct(width) " " scale " OWidth_" recipe
        src = src " " oct(x) " " oct(y) " " val(x) " " val(y) " " dst(x) " " dst(y) " certU" x " certU" y
        h = (spill ? "oz" : "om") opname width " " X " " Y (spill ? "" : " oReg" home[x] " oReg" home[y])
        unit = "Mem"
    }
    plan = "certPlan" i
    print "def " plan " : OStep := " p
    print "def certData" i " : XTape := xJoin certWire" i " certData" j
    print "def certText" i " : XTape := xJoin " seg " certText" j
    print "def certSheet" i " : OSheet := oCons (certLab " le(i) ") " seg " oDrop oDrop " plan " certSheet" j
    print "theorem certProof" i " : OSuffix " prefix " certR " le(i) " certEnd certData" i " certText" i " certSheet" i " :="
    print "  OSuffix_row " prefix " certR " le(i) " " le(j) " certEnd certWire" i " " seg " certData" j " certText" j
    print "    " plan " certSheet" j " " plus(i,1)
    print "    (OStatement_" src ")\n    " extent(pos[i],n)
    print "    " bind(unit,"oDrop","oDrop",h) " certProof" j
}
FILENAME == ARGV[1] { for (field = 1; field <= NF; field++) S[sn++] = $field+0; next }
FILENAME == ARGV[2] { for (field = 1; field <= NF; field++) E[en++] = $field+0; next }
END {
    if (bad) exit 1
    size = objectFile(symbol)
    objectHomes(size,returns)
    mode = oct(spill)
    prefix = mode " certF certG certLab certN"
    maps()
    leave()
    for (cursor = rows-1; cursor >= 0; cursor--) row(cursor)
    oqEntry()
}
