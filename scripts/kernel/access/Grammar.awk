# The printed terms are proposals, not facts. Each step checks the next
# instruction against the actual quotation and the carry at its right.
function fail(why) {
    bad=1
    print "kernel grammar: " why " at " FILENAME ":" FNR > "/dev/stderr"
    exit 1
}
function small(n) {
    if (n<0 || n>510) fail("frame size")
    return n<=255 ? sprintf("ib%02x",n) : "(add ibff " small(n-255) ")"
}
function mark(i,    r) {
    r=i<ports ? ports-i : 0
    return "(vpMark " small(r) " " small(k[i]) " " small(h[i]) ")"
}
BEGIN { ports=477 }
FILENAME==ARGV[1] {
    if ($1!="site") next
    if ($2!=count+0 || $7!~/^[0-9]+$/) fail("site order")
    i=$2+0
    op[i]=$4; h[i]=$7+0
    k[i+1]=op[i]=="z" ? h[i] : k[i]+0
    count++
    next
}
FILENAME==ARGV[2] {
    if (whole) fail("extra unit")
    if ($0=="BoundWhole.form") {whole=1; next}
    if ($0!~/^BoundUnit(0|[1-9][0-9]*)[.]form$/) fail("unit name")
    id=substr($0,10,length($0)-14)
    if (n ? id+0<=ids[n]+0 : id!="0") fail("unit order")
    ids[++n]=id
    next
}
function push(i,s,    kw) {
    if (i<ports) return "(vpRaw (vrFront " s " (refl Nat zero) holds_yes (fun (l : NList) => refl SeSite " s ")) "
    if (op[i]=="x" || op[i]=="Q") kw="vpBegin " s " " small(k[i])
    else if (op[i]=="z") return "(vrSet " s " " small(k[i]) " " small(h[i]) " (refl Bit yes) vrCost" h[i] " "
    else kw="vpNormal " s
    return "(" kw " (refl Bit yes) "
}
function emit(unit,from,to,    file,src,line,j,pages,i,p,s,t,a,steps,m,proof,block,tail,dec,var,page) {
    dec=from<ports?"vrDecode":"d"
    var=from<ports?"":" (d : DcDecode)"
    file="Grammar" unit ".form"
    print "import BoundUnit" unit > file
    print "import PureJoin\nimport PureSet\nimport PureBytes\nimport PureWords\nimport GrammarSlots" > file
    src="BoundPage" unit ".form"
    i=from
    while ((getline line < src)>0) {
        if (line!~/^def imPage[0-9]+ /) continue
        p=i
        s="def imPage" p " : SeImage := sePush "
        if (index(line,s)!=1) fail("unexpected page at " p)
        t=substr(line,length(s)+1)
        if (!sub(/ \(seEnd\)\)*$/,"",t)) fail("bad terminator")
        m=split(t,a,/ \(sePush /)
        if (m<1 || i+m>to) fail("bad page width")
        proof=""
        for (j=1;j<=m;j++) proof=proof push(i++,a[j])
        proof=proof "(vpEmpty " dec " " mark(i) ")"
        for (j=1;j<=m;j++) proof=proof ")"
        print "theorem vrPage" p var " : VpPiece " dec " imPage" p " " small(m) " " mark(p) " " mark(i) " := " proof > file
        page=from<ports ? "vrPage" p : "(vrPage" p " d)"
        block=pages++ ? "(vpPair " block " " page ")" : page
    }
    close(src)
    if (i!=to) fail("missing sites for " unit)
    print "def VrSlot" unit " (s : Slab) : Prop := " (from<ports?"":"forall (d : DcDecode), ") "VpPiece " dec " (slabImage s) sites" unit " " mark(from) " " mark(to) > slots
    print "theorem vrOpen" unit " (s : Slab) (p : VrSlot" unit " s) : VpPiece vrDecode (slabImage s) sites" unit " " mark(from) " " mark(to) " := p" (from<ports?"":" vrDecode") > slots
    print "theorem vrBlock" unit " : VrSlot" unit " imBlock" unit " := " (from<ports?"":"fun (d : DcDecode) => ") block > file
    close(file)
}
# Join the small proofs in exactly the same order as Coverage.awk.
# Each size is checked against the corresponding BoundSize definition.
function join(l,r,what,    m,a,b,start,stop,x) {
    start=ids[l]; stop=ids[r+1]
    if (l==r) {
        if (what=="tree") return "u" start
        if (what=="sites") return "sites" start
        if (what=="proof") return "(vrOpen" start " u" start " p" start ")"
        return "(geLeaf sites" start " " sprintf("(alBits 0x%x)",stop-start) " decide)"
    }
    m=int((l+r)/2)
    a=join(l,m,what); b=join(m+1,r,what)
    if (what=="size") return "(geeJoin " sprintf("(alBits 0x%x)",stop-start) " " a " " b " decide)"
    x=what=="tree" ? "slabPair" : what=="sites" ? "add" : "vpPair"
    return "(" x " " a " " b ")"
}
END {
    if (bad || !whole || n<2 || count<=ports) exit 1
    slots="GrammarSlots.form"
    print "import PureCheck\nimport BoundWhole" > slots
    ids[n+1]=count
    for (u=1;u<=n;u++) emit(ids[u],ids[u]+0,ids[u+1]+0)
    close(slots)
    file="ApplySyntax.form"
    print "import GrammarSlots\nimport PureJoin\nimport PureExtent\nimport ElfExtent" > file
    printf "theorem admittedSyntax (" > file
    for (u=1;u<=n;u++) printf "u%s ",ids[u] > file
    print ": Slab)" > file
    for (u=1;u<=n;u++) print "  (p" ids[u] " : VrSlot" ids[u] " u" ids[u] ")" > file
    subjects=join(1,n,"tree")
    print "  : VrExtent " subjects " :=" > file
    print "  vrSeal " subjects " " join(1,n,"sites") > file
    print "    " join(1,n,"size") > file
    print "    " join(1,n,"proof") > file
    close(file)
}
