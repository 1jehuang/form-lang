# Reify the ordered rows and the exact @payload bytes (including ECALL).
# A vector program has one leading group-count record. Clear witnesses
# are threaded through all subsequent uses; they are not assumptions.
function mvRow(i,    p,k) {
    p=32*i
    k=ohCell(p)
    if (k < 8) { ohRow(i); return }
    if (k < 16 || k > 29 || ((i == 0) != (k == 16))) reject("invalid mixed row")
    op[i]=k; a[i]=ohCell(p+8); b[i]=ohCell(p+16); c[i]=ohCell(p+24)
    if (i == 0) {
        groups=a[i]
        if (groups < 1 || groups > 16 || b[i] || c[i]) reject("invalid group count")
    } else {
        if (a[i] >= groups) reject("inactive vector group")
        if (k >= 19 && k <= 21) ohUse(b[i])
        else if (b[i] >= groups) reject("inactive source group")
        if (k >= 22 ? c[i] >= groups : c[i]) reject("invalid last operand")
    }
}
function mvLive(i,    j,s,d) {
    s="(mvHere bank" i " " oct(i) " MVIndex_v" i ")"
    d=i+1
    for (j=d; j<groups; j++) {
        s="(mvKeep bank" j " " oct(i) " " oct(j) " " s " MVIndex_v" j \
          " (OWithin_fits " le(d) " " le(j-d) " " le(j) " " low(d) " " low(j-d) " " plus(d,j-d) "))"
    }
    return s
}
function mvSetup(    j,k) {
    print "def bank0 : MVReset := mvEmpty" > root
    print "def clear0 : XTape := xEmpty" > root
    print "theorem wiped0 : MVClear b00 clear0 bank0 := MVClear_nil" > root
    for (j=0; j<groups; j++) {
        k=j+1
        print "def bank" k " : MVReset := mvGrow bank" j " " oct(j) > root
        print "def clear" k " : XTape := xJoin clear" j " " tape(E,40+4*j,4) > root
        print "theorem wiped" k " : MVClear " oct(k) " clear" k " bank" k " :=" > root
        print "  MVClear_next " oct(j) " clear" j " bank" j " MVIndex_v" j " wiped" j > root
    }
    for (j=0; j<groups; j++)
        print "theorem active" j " : MVLive bank" groups " " oct(j) " := " mvLive(j) > root
}
function mvTerm(i,    j,k,x,y,z,s,plan,at,f,args3,scalar,key,prefix) {
    j=i+1; k=op[i]; x=a[i]; y=b[i]; z=c[i]
    f="bank" groups
    at=" " f " certLab certN " le(i) " "
    args3=oct(x) " " oct(y)
    if (k < 8) {
        scalar=rvFields(i)
        plan="mvScalar (" rvAction ")"
        s="scalar" at "row" i " code" i " (" rvAction ") " scalar
    } else if (k < 19) {
        plan=(k==17 ? "mvMove " : "mvFlip ") args3
        s=(k==17 ? "move" : "flip") at args3 " active" x " active" y
    } else if (k < 22) {
        plan=(k==19 ? "mvBroadcast " : (k==20 ? "mvLoad " : "mvStore ")) args3
        s=(k==19 ? "splat" : (k==20 ? "load" : "store")) at args3 " active" x " " rvLegal(y+5)
    } else {
        args3=args3 " " oct(z)
        key=names[k-21]
        plan="mvBinary " oct(k-21) " " args3
        s="pair" at oct(k) " " args3 " " oct(k-21) " " oct(k==24 ? 2 : 0) " " oct(bits[k-21])
        s=s " MVTag_" key " MVBin_" key " active" x " active" y " active" z
    }
    printf "%s", digits[i] > root
    print "def row" i " : XTape := " tape(S,32*i,32) > root
    print "def code" i " : XTape := " tape(E,pos[i],pos[j]-pos[i]) > root
    print "def wire" i " : XTape := xJoin row" i " wire" j > root
    print "def text" i " : XTape := xJoin code" i " text" j > root
    print "def run" i " : MVAction := " plan > root
    prefix=le(i) " " le(pos[i]) " " le(pos[j])
    print "def book" i " : MVAddRows := mvPush " prefix " row" i " code" i " run" i " book" j > root
    print "theorem part" i " : MVChunk" at "certN wire" i " text" i " book" i " :=" > root
    print "  mvIntro" at le(j) " certN " le(pos[i]) " " le(pos[j]) " row" i " code" i " wire" j " text" j " run" i " book" j > root
    print "    " low(i) " " plus(i,1) " (MVRecord_" s ")" > root
    print "    " witness(i) " " witness(j) " " span(pos[i],pos[j]) " part" j > root
}
FILENAME == ARGV[1] { for (f=1; f<=NF; f++) S[sn++]=$f+0; next }
FILENAME == ARGV[2] {
    if (NF!=1 || $1 !~ /^[0-9]+$/ || $1>255) reject("bad RVV payload byte")
    E[en++]=$1+0; next
}
END {
    if (bad) exit 1
    if (!out || !sn || sn%32 || sn>4194304 || en<4 || en%4) reject("invalid mixed program size")
    rows=sn/32; origin=0; stop=en-4
    split("add sub multiply bitand bitor bitxor left right",names)
    # Proposed OP-V bits 31:25, including the unmasked bit. MVBin
    # checks the proposed function against each original compact tag.
    split("1 5 75 19 21 23 75 81",bits)
    for (i=0; i<rows; i++) {
        mvRow(i)
        pos[i]=pc+0
        if (!i) {
            if (op[i]!=16) reject("missing group count")
            pc=40+4*groups
        } else if (op[i]<8) rvAdvance(i)
        else pc+=(op[i]==20 || op[i]==21 ? 32 : 4)
        if (pc>stop) reject("short mixed payload")
    }
    if (pc!=stop) reject("unclaimed mixed bytes")
    pos[rows]=pc
    root=layout=out "/Vector.form"
    # Imports, original program and its own proofs precede this fragment.
    labels=rvPage(0,17,1) " " rvPage(0,17,256) " " rvPage(0,17,65536)
    print "def certLab : OLayout := oLabel " labels > root
    print "def certN : XTape := " le(rows) > root
    for (i=0; i<=rows; i++) point(i,root)
    mvSetup()
    print "def wire" rows " : XTape := xEmpty" > root
    print "def text" rows " : XTape := xEmpty" > root
    print "def book" rows " : MVAddRows := mvNone" > root
    print "theorem part" rows " : MVChunk bank" groups " certLab certN certN certN wire" rows " text" rows " book" rows " :=" > root
    print "  MVChunk_done bank" groups " certLab certN certN " within(rows) > root
    for (i=rows-1; i>0; i--) mvTerm(i)
    print "def wire0 : XTape := xJoin " tape(S,0,32) " wire1" > root
    print "def code0 : XTape := " rvBytes(0,pos[1]) > root
    print "def payload : XTape := xJoin code0 (xJoin text1 " tape(E,stop,4) ")" > root
    print "theorem initial : RVSpan (oShort b00) code0 " address(1) " := " span(0,pos[1]) > root
    print "theorem vectorLinked : MVChecked certN wire0 payload :=" > root
    print "  fun (link : MVLinkLaw) => link certLab certN " oct(groups-1) " clear" groups " bank" groups " wire1 text1 book1 " low(rows) > root
    print "    mvFirst MVIndex_v" (groups-1) " wiped" groups " initial part1" > root
    close(root)
}
