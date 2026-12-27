# Reconstruct Coverage's balanced cut from the inventory alone.
function fail() {
    print "access install: invalid unit inventory at line " NR > "/dev/stderr"
    failed=1
    exit 1
}
# All leaves have the budget remaining at their actual tree depth.
# This is merely a proof search strategy: Form decides each small
# extent inequality from BoundSize, then proves the sum by fitPair.
function fit(l,r,k,   mid,n,t) {
    if (l==r) {
        n=start[l]
        return sprintf("(fitUnit octets%s ib%02x decide)",n,k)
    }
    mid=int((l+r)/2)
    t=fit(l,mid,k-1)
    return sprintf("(fitPair ib%02x %s %s)",k-1,t,fit(mid+1,r,k-1))
}
function tree(l,r,   mid) {
    if (l==r) return "u" start[l]
    mid=int((l+r)/2)
    return "(slabPair " tree(l,mid) " " tree(mid+1,r) ")"
}
whole { fail() }
$0=="BoundWhole.form" { whole=1; next }
{
    if ($0 !~ /^BoundUnit(0|[1-9][0-9]*)\.form$/ || count>=1023) fail()
    n=substr($0,10,length($0)-14)
    # Compare canonical decimal strings without rounding large offsets.
    if (!count && n!="0") fail()
    if (count && (length(n)<length(prev) ||
        (length(n)==length(prev) && ("x" n)<=("x" prev)))) fail()
    start[++count]=prev=n
}
END {
    if (failed) exit 1
    if (!whole || count<2) fail()
    expr=tree(1,count)
    # Both roots invoke imWhole0 with identical unit and proof arguments.
    # Only the text protection theorem needs the total extent bound.
    print "import BoundWhole"
    if (loans) {
        print "import LoanInstalled"
        printf "theorem admittedLoans ("
    } else {
        print "import KernelAdmission"
        dim=expr; gsub("slabPair","add",dim); gsub("u","octets",dim)
        print "theorem fitEnd : Le (add fitBase " dim ") asFloor :="
        print "  acText fitBase " dim " fitStart " fit(1,count,21)
        printf "theorem admittedAccess ("
    }
    for (i=1;i<=count;i++) printf "u%s ",start[i]
    print ": Slab)"
    for (i=1;i<=count;i++) {
        n=start[i]
        print "  (m" n " : SlabHas u" n " sites" n " octets" n ")"
    }
    if (loans) print "  : LyInstalled " expr " :="
    else print "  : KernelAdmission " expr " (alLit 0x10000c) :="
    printf "  %s (imWhole0", (loans ? "lyAdmit" : "kiAdmit")
    for (i=1;i<=count;i++) printf " u%s",start[i]
    for (i=1;i<=count;i++) printf " m%s",start[i]
    print (loans ? ")" : ") fitEnd")
}
