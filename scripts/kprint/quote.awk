# Quote only decimal input octets. No opcode, reachability or safety decisions
# live here. Form reconstructs all windows, their offsets, tries and lengths.
function fail(reason) { print "print input: " reason > "/dev/stderr"; bad=1; exit 1 }
function binary(x,    s,t) {
    s=""; t=""
    while (x) { s=s "(n" (x%2) " "; t=t ")"; x=int(x/2) }
    return s "nz" t
}
function byte(x) { return sprintf("y%x",x) }
function put(x) { return sprintf("j%x",x) }
function chunk(a,b,prefix,    last,i,j,n,part,name) {
    last="kbnil"; n=0
    for (i=b; i>a; i-=128) {
        part=last
        for (j=i-1; j>=a && j>=i-128; j--)
            part="(" put(data[j]) " " part ")"
        name=prefix n++
        print "def " name " : KB := " part
        last=name
    }
    return last
}
BEGIN {
    # putByte, kPuts, all four callers, and the range through the last
    # printed terminator. The remaining bytes are arbitrary in Form.
    emit=5552; emitEnd=5569; scan=6387; scanEnd=6465
    lo=7488; hi=10256; ro=139264; stop=ro; size=0
    edge[0]=3392; edge[1]=3493; edge[2]=4868; edge[3]=4977; edge[4]=6160
    for (i=0;i<4;i++) group[i]="(nilL KrRowN)"
}
FILENAME!="-" {
    if (NF<4 || NF>45) fail("bad site length")
    for (i=1;i<=NF;i++) if ($i !~ /^[0-9]+$/ || $i>=4294967296 || (i>3 && $i>255)) fail("bad site field")
    if ($1 >= $2 || $1<=previous || $3<1183744 || $3+NF-3>=1184613) fail("bad site location")
    previous=$1
    end=ro+$3-1183744+NF-3+1
    if (end>stop) stop=end
    while (g<4 && $1>=edge[g+1]) g++
    if (g>=4 || $1<edge[g+0] || $2+9>edge[g+1]) fail("site crosses a caller boundary")
    if (!uses[$2]++) calls++
    bs="(nilL N)"
    for (i=NF;i>=4;i--) bs="(consL N " byte($i) " " bs ")"
    site[++sites]="(krrowN " binary($1) " " binary($2) " " binary($3) " " bs ")"
    id[sites]="kSite" $1
    owner[sites]=g+0
    next
}
{
    for (i=1;i<=NF;i++) {
        if ($i !~ /^[0-9]+$/ || $i>255) fail("non-byte data")
        if ((size>=emit && size<emitEnd) || (size>=scan && size<scanEnd) ||
            (size>=lo && size<hi) || (size>=ro && size<stop)) data[size]=$i
        size++
    }
}
END {
    if (bad) exit 1
    if (size<stop || size>=4294967296 || sites!=10 || calls!=6) fail("incomplete image or inventory")
    print "import KPrintWindow"
    print "import KPrintPartition"
    # Share binary tails and partial applications. This keeps the complete
    # linked proof and its dependencies inside the ordinary import limit.
    print "def y0:N:=nz"
    for (i=1;i<256;i++) print "def " byte(i) ":N:=n" i%2 " " byte(int(i/2))
    for (i=0;i<256;i++) print "def " put(i) ":KB->KB:=kbcons " byte(i)
    putByte=chunk(emit,emitEnd,"kEmit")
    puts=chunk(scan,scanEnd,"kScan")
    text=chunk(lo,hi,"kText")
    literals=chunk(ro,stop,"kLiterals")
    print "def kWindows : List Kw := consL Kw (pair N KB " binary(emit) " " putByte ") (consL Kw (pair N KB " binary(scan-emitEnd) " " puts ") (consL Kw (pair N KB " binary(lo-scanEnd) " " text ") (consL Kw (pair N KB " binary(ro-hi) " " literals ") (nilL Kw))))"
    print "def kTail : N := " binary(size-stop)
    print "def kFileSize : N := " binary(size)
    for (i=1;i<=sites;i++) print "def " id[i] " : KrRowN := " site[i]
    for (i=sites;i>=1;i--) {
        g=owner[i]; group[g]="(consL KrRowN " id[i] " " group[g] ")"
    }
    for (i=0;i<4;i++) print "def kGroup" i " : List KrRowN := " group[i]
}
