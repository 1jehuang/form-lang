# LC_ALL=C. Authenticated linked model and GuardLink's complete, ordered
# site stream. The single kSwitch between guard and test is NOT a guard.
# Form checks each successor against the same qzZone used by QpVisit.
function fail(s) { bad=1; print "guard returns: " s > "/dev/stderr"; exit 1 }
function nat(x) { return x~/^(0|[1-9][0-9]*)$/ && x+0<=2147483647 }
function bits(x,  v) {
    if (x<0 || x>2147483647 || x!=int(x)) fail("invalid margin")
    if (!x) return "nz"
    if (x<16) return "(n" x%2 " " bits(int(x/2)) ")"
    return "(jjHex" sprintf("%x",x%16) " " bits(int(x/16)) ")"
}
function pair(a,b,   m,x,y,k) {
    if (a==b) { view[pc[a]]="(jjAt jjPc" pc[a] ")"; return pc[a] }
    m=int((a+b)/2)
    x=pair(a,m); y=pair(m+1,b); k="s" pc[a] "t" pc[b]
    view[k]="(jjPair " view[x] " " view[y] ")"
    print "def jjSet" k " : JjList := jjPair jjSet" x " jjSet" y
    print "theorem jjCheck" k " : JjProof jjSet" k " := jjJoin jjSet" x " jjSet" y " jjCheck" x " jjCheck" y
    return k
}
BEGIN {
    low[0]=845;  high[0]=989
    low[1]=992;  high[1]=5577
    low[2]=8046; high[2]=101518
    low[3]=102044
}
FILENAME==ARGV[1] && $1=="site" {
    if (NF!=10 || !nat($2) || $2!=ns++) fail("site order")
    if ($9=="userOk" && !found) { target=$2; found=1 }
    if ($4=="C" || $5=="c") call[$2]=$6
    if ($4=="m" && $5=="w") store[$2]=1
    next
}
FILENAME==ARGV[2] {
    if (NF!=7 || !nat($1) || (seen && $1<=last)) fail("guard order")
    seen=1; last=$1
    if ($4!="C" || $6!=target) next
    if ($5!="c" || !($1 in call) || ("x" call[$1])!=("x" sprintf("%x",target))) fail("wrong call " $1)
    if (!(($1+1) in store)) fail("missing return store " $1)
    pc[++n]=$1; delete call[$1]
}
END {
    if (bad) exit 1
    if (!found || !nat(probes) || !n || n!=probes) fail("incomplete inventory")
    for (i in call) if (("x" call[i])==("x" sprintf("%x",target))) fail("unmatched site " i)
    print "import JettyHoles"
    for (i=0;i<16;i++) {
        e="x"
        for (j=8;j;j=int(j/2)) e="(n" int(i/j)%2 " " e ")"
        print "def jjHex" sprintf("%x",i) " (x : N) : N := " e
    }
    for (i=1;i<=n;i++) {
        x=pc[i]
        for (j=3;j>=0 && x<low[j];j--) {}
        if (j<0 || (j<3 && x+2>high[j])) fail("inside guard at " x)
        print "def jjPc" x " : N := " bits(x)
        print "def jjSet" x " : JjList := jjAt jjPc" x
        tail=j==3?" decide":" " bits(high[j]-x-2) " decide decide"
        print "theorem jjCheck" x " : JjProof jjSet" x " := jjGap" j " jjPc" x " " bits(x-low[j]) tail
    }
    id=pair(1,n)
    # Use the same tree inline in the public type. This keeps the
    # 675 private proof-node names out of downstream declarations;
    # jjVerified still checks conversion from the complete proof tree.
    print "def jjCalls : JjList := " view[id]
    print "theorem jjVerified : JjProof jjCalls := jjCheck" id
}
