# Propose a proof for the exact serialized program and physical ELF
# payload, not for a second invocation of the emitter. Each computed
# address and opcode witness is checked by Form against literal bytes.
function reject(why) {
    bad = 1
    print "RV input: " why > "/dev/stderr"
    exit 1
}
function rvLegal(n) {
    if (n < 5 || n > 31) reject("reserved register")
    return (n < 16 ? "rvOrd" : "RVOrdinary_x") n
}
function within(i) {
    return "(OWithin_fits " le(i) " " le(rows-i) " certN " low(i) " " low(rows-i) " " plus(i,rows-i) ")"
}
# Width as a sequence of four-byte increments, not a claimed size.
function span(p,end,    w,z) {
    z = p - origin
    w = "(rvUnit " le(z) " " le(z+4) args(E,p,4) " " low(z) " " plus(z,4) ")"
    if (p+4 == end) return w
    return "(rvMerge " le(z) " " le(z+4) " " le(end-origin) " " tape(E,p,4) " " tape(E,p+4,end-p-4) " " w " " span(p+4,end) ")"
}
function address(i) { return "(certLab " le(i) ")" }
function witness(i) { return "pointer" i }
function point(i,path,    a) {
    if (seen[i]==path) return
    seen[i] = path
    a = le(pos[i]-origin)
    print "theorem " witness(i) " : RVOffset " address(i) " " a " := rvHere " a > path
}
function route(i,    t,neg,d,pc,to,limit,delta,raw,how,move,cert) {
    t = tgt[i]
    neg = t < i
    d = neg ? i-t : t-i
    pc = pos[i]-origin
    to = pos[t]-origin
    limit = op[i] == 6 ? 4096 : 1048576
    if (to-pc < -limit || to-pc >= limit) reject("jump out of range")
    delta = to-pc + (neg ? 4294967296 : 0)
    how = neg ? "back" : "forward"
    move = plus(neg ? t : i, d)
    cert = "(rv_" how " certLab certN " le(i) " " le(d) " " le(t) oqDigits(delta,4) " " low(i) " " low(d) " " within(t) " " move
    cert = cert " " le(pc) " " le(to) " " witness(i) " " witness(t) " " low(pc) " " low(to) " " plus(pc,delta) ")"
    raw = " " oct(neg) " " le(d) " " le(to)
    if (op[i] == 6) raw = raw oqDigits(delta%65536,2) " " rvLegal(a[i]+5)
    else raw = raw oqDigits(delta%16777216,3)
    return raw " " cert
}
function quote(i,    j,k,x,y,z,u,v,w,at,s,plan,raw,body,term) {
    j = i+1
    k = op[i]
    x = a[i]; y = b[i]; z = c[i]
    u = oct(x+5)
    at = " certLab certN " le(i) " "
    if (k == 0) {
        v = tape(S,32*i+16,8)
        s = "literal" at oct(x) args(S,32*i+16,8) " code" i " " digit[i]
        plan = "rvPlain (rvPlanLiteral " u " " v ")"
    } else if (k <= 2) {
        v = oct(y+5); w = oct(z+5)
        s = (k==1 ? "add" : "sub") at oct(x) " " oct(y) " " oct(z) " " rvLegal(x+5) " " rvLegal(y+5) " " rvLegal(z+5)
        plan = "rvPlain (rvPlan" (k==1 ? "Add" : "Sub") " " u " " v " " w ")"
    } else if (k <= 4) {
        s = (k==3 ? "load" : "store") at oct(x) " " oct(y) " " rvLegal(x+5) " " rvLegal(y+5)
        plan = "rvPlain (rvPlan" (k==3 ? "Ld" : "Sd") " " u " " oct(y+5) ")"
    } else if (k == 5) {
        s = "fence" at
        plan = "rvPlain rvPlanFence"
    } else {
        s = (k==6 ? "branch" at oct(x) : "jump" at) route(i)
        plan = (k==6 ? "rvIfZero " u : "rvGoTo") " " le(pos[tgt[i]]-origin)
    }
    raw = tape(S,32*i,32)
    body = tape(E,pos[i],pos[j]-pos[i])
    term = digits[i]
    term = term "def row" i " : XTape := " raw "\n"
    term = term "def code" i " : XTape := " body "\n"
    term = term "def wire" i " : XTape := xJoin row" i " wire" j "\n"
    term = term "def text" i " : XTape := xJoin code" i " text" j "\n"
    term = term "def run" i " : RVAction := " plan "\n"
    term = term "def book" i " : RVAddRows := rvPush " le(i) " " le(pos[i]-origin) " " le(pos[j]-origin) " row" i " code" i " run" i " book" j "\n"
    term = term "theorem part" i " : RVChunk certLab certN " le(i) " certEnd wire" i " text" i " book" i " :=" "\n"
    term = term "  rvIntro" at le(j) " certEnd " le(pos[i]-origin) " " le(pos[j]-origin) " row" i " code" i " wire" j " text" j " run" i " book" j "\n"
    term = term "    " low(i) " " plus(i,1) " (RVRecord_" s ")" "\n"
    term = term "    " witness(i) " " witness(j) " " span(pos[i],pos[j]) " part" j "\n"
    return term
}
# A proof root has a bounded source buffer. Keep every literal proof
# and every expansion together; never split a row, rebase a target, or
# substitute a local table for the file-wide offsets.
# Keep each subtree shared. Expanding the entire lookup table at every
# use of the same PC overwhelms the converter on real seed programs.
function rvPage(n,k,scale,    a,b,p,name) {
    if (k < 5) p = page(n,k,scale,origin)
    else {
        a = rvPage(n,k-1,scale)
        if (n+2^k > rows) return a
        b = rvPage(n+2^k,k-1,scale)
        p = "oSplit" k " " a " " b
    }
    if (k < 7) return "(" p ")"
    if (!(p in subtree)) {
        name = "labelNode" (++nodes)
        subtree[p] = name
        print "def " name " : OPage := " p > layout
    }
    return subtree[p]
}
function interval(first,last,body,    path,k) {
    path = out "/Range" first ".form"
    print "import Layout" > path
    for (k=first; k<=last; k++) {
        point(k,path)
        if (k<last && k in tgt) point(tgt[k],path)
    }
    print "def certEnd : XTape := " le(last) > path
    print "def wire" last " : XTape := xEmpty" > path
    print "def text" last " : XTape := xEmpty" > path
    print "def book" last " : RVAddRows := rvNone" > path
    print "theorem part" last " : RVChunk certLab certN certEnd certEnd wire" last " text" last " book" last " := RVChunk_done certLab certN certEnd " within(last) > path
    printf "%s", body > path
    print "theorem range" first "to" last " : RVChunk certLab certN " le(first) " " le(last) " wire" first " text" first " book" first " := part" first > path
    close(path)
    cut[first] = last
}
function joinRanges(first,    mid,name,rest,span) {
    mid = cut[first]
    name = "group" first
    span = "certLab certN " le(first) " " le(mid)
    if (mid == rows) {
        print "def " name " : RVParts := rvRange " span > root
        print "theorem ready" first " : RVConnected " span " " name " := rvSingle " span > root
    } else {
        rest = joinRanges(mid)
        print "def " name " : RVParts := rvPair (rvRange " span ") " rest > root
        print "theorem ready" first " : RVConnected certLab certN " le(first) " certN " name " :=" > root
        print "  rvConnect " span " certN (rvRange " span ") " rest " (rvSingle " span ") ready" mid > root
    }
    return name
}
# The envelope check is not the proof. Bind the ELF header, its two
# sizes, reset PC, MRET handoff and all 800 monitor bytes in Form too.
function rvBytes(p,n) {
    if (n <= 64) return tape(E,p,n)
    return "(xJoin " tape(E,p,64) " " rvBytes(p+64,n-64) ")"
}
function rvEntry(    bytes,size) {
    bytes = en - origin
    size = en - 4096
    print "import RvBootContract" > root
    print "import RvEntryHeader" > root
    print "import MonitorBundle" > root
    print "theorem headerLinked : RBHeader " rvBytes(0,120) " " le(size) " " le(bytes) " :=" > root
    print "  rbHeaderChecked" oqDigits(bytes,4) > root
    print "def fileEntry : XTape := " rvBytes(4096,240) > root
    print "theorem entryLinked (proved : RBLink rbResetWord rbEntry) : RBLink rbResetWord fileEntry := proved" > root
    print "def fileMonitor : XTape := " rvBytes(6144,800) > root
    print "theorem monitorLinked : MTEqual mtImageBytes fileMonitor := mtRefl fileMonitor" > root
}
FILENAME == ARGV[1] { for (f = 1; f <= NF; f++) S[sn++] = $f+0; next }
FILENAME == ARGV[2] { for (f = 1; f <= NF; f++) E[en++] = $f+0; next }
END {
    if (bad) exit 1
    if (!out) reject("missing proof directory")
    if (!sn || sn%32 || sn > 4194304) reject("invalid scalar program length")
    rows = sn/32
    origin = 20480
    stop = origin + 4*(rvEnvelope(template)-1)
    pc = origin
    for (i = 0; i < rows; i++) {
        ohRow(i)
        pos[i] = pc
        if (op[i] >= 8) reject("not a scalar RV64 row")
        if (op[i] == 0) {
            pc = rvDigits(pc,stop,a[i]+5,"value" i)
            digit[i] = digitProof
            digits[i] = digitTerms
        } else pc += (op[i]==2 ? 16 : (op[i]==3 || op[i]==4 ? 12 : 4))
        if (pc > stop || pc-pos[i] > 32) reject("invalid expansion width")
    }
    pos[rows] = pc
    if (pc != stop) reject("unclaimed payload bytes")
    layout = out "/Layout.form"
    print "import RvParts" > layout
    labels = rvPage(0,17,1) " " rvPage(0,17,256) " " rvPage(0,17,65536)
    print "def certLab : OLayout := oLabel " labels > layout
    print "def certN : XTape := " le(rows) > layout
    close(layout)
    # The native normalizer shares a finite reduction budget across
    # each root. Larger tables need more work per address lookup.
    block = (rows > 1536 ? 12 : (rows > 512 ? 20 : (rows > 128 ? 32 : 48)))
    last = rows
    for (i = rows-1; i >= 0; i--) {
        piece = quote(i)
        if (length(body)+length(piece) > 102000 || last-i > block) {
            interval(i+1,last,body)
            last = i+1
            body = ""
        }
        body = body piece
    }
    interval(0,last,body)
    root = out "/Payload.form"
    if (last == rows) {
        print "import Range0" > root
        rvEntry()
        print "theorem payloadLinked : RVChecked certN wire0 (xJoin text0 " tape(E,stop,4) ") :=" > root
        print "  fun (accept : RVLinkLaw) => accept certLab certN wire0 text0 book0 " low(rows) " rvFirst part0" > root
        data = "certN wire0 (xJoin text0 " tape(E,stop,4) ")"
        print "theorem payloadStarted (start : RBLink rbResetWord rbEntry) (accept : RVLinkLaw) : RBArtifact rbResetWord fileEntry " data " :=" > root
        print "  entryLinked start " data " (payloadLinked accept)" > root
        print "theorem payloadReported (start : RBLink rbResetWord rbEntry) (accept : RVLinkLaw) : MTBundle rbResetWord fileEntry fileMonitor " data " :=" > root
        print "  mtBundle rbResetWord fileEntry fileMonitor " data " monitorLinked (payloadStarted start accept)" > root
    } else {
        print "import Layout" > root
        rvEntry()
        joinRanges(0)
        print "theorem payloadLinked : RVComplete certN " tape(E,stop,4) " group0 :=" > root
        print "  rvClose certLab certN group0 " low(rows) " rvFirst ready0" > root
        print "theorem payloadStarted (start : RBLink rbResetWord rbEntry) : RBRanges rbResetWord fileEntry certN " tape(E,stop,4) " group0 :=" > root
        print "  rbJoin rbResetWord fileEntry (entryLinked start) certLab certN group0 " low(rows) " rvFirst ready0" > root
        print "theorem payloadReported (start : RBLink rbResetWord rbEntry) : MTRanges rbResetWord fileEntry fileMonitor certN " tape(E,stop,4) " group0 :=" > root
        print "  mtRanges rbResetWord fileEntry fileMonitor (entryLinked start) monitorLinked certLab certN group0 " low(rows) " rvFirst ready0" > root
        for (i=0; i<rows; i=cut[i]) print i, cut[i]
    }
    close(root)
}
