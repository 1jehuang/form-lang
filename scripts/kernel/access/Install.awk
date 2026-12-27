# Reconstruct Coverage's balanced cut with the ordered, checked unit inventory.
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
# Thread the checked prefix only up the left edge of the balanced cut.
function entry(l,r,    mid) {
    if (l==r) return "(geFirstEntry m0)"
    mid=int((l+r)/2)
    return "(guFrontPair " tree(l,mid) " " tree(mid+1,r) " " entry(l,mid) ")"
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
    # The publisher requires both roots. Reconstruct one identical port
    # tree; splitting imports bounds the size of a native Form invocation.
    if (apply) {
        image=1
        if (apply=="os") {
            from="InstalledOS"; result="WholeOS"; name="installedOS"
        } else if (apply=="reset") {
            from="InstalledReset"; via="installedReset"; result="RxPrepared"; name="installedTables"
        } else if (apply==1) {
            from="InstalledKernel"; via="installedKernel"; result="WholeKernel"; name="installedImage"
        } else fail()
        print "import " from "\nimport InstalledPort"
        printf "theorem %s (",name
    } else if (image) {
        print "import GlobalPort\nimport ElfExtent"
        printf "theorem admittedPort ("
    } else if (loans) {
    # Same ordered leaves and balanced cut. Inline the imWhole0 proof
    # in the loan root so its large argument list is elaborated only once.
    # The caller has already matched BoundWhole and every page to the link.
        print "import SystemAssembly"
        while ((getline line < "BoundWhole.form")>0) {
            if (line~/^import BoundSize[0-9]+$/) print line
            if (line~/^  slabFinish [(]slabMerge /) {
                if (body) fail()
                body=substr(line,3)
            }
        }
        if (close("BoundWhole.form")!=0 || !body) fail()
        print "import LoanInstalled"
        printf "theorem admittedLoans ("
    } else {
        print "import BoundWhole\nimport KernelAdmission"
        proof=fit(1,count,21)
        dim=expr; gsub("slabPair","add",dim); gsub("u","octets",dim)
        print "theorem fitEnd : Le (add fitBase " dim ") asFloor :="
        print "  acText fitBase " dim " fitStart " proof
        printf "theorem admittedAccess ("
    }
    for (i=1;i<=count;i++) printf "u%s ",start[i]
    print ": Slab)"
    for (i=1;i<=count;i++) {
        n=start[i]
        print "  (m" n " : " (image && i==1 ? "GeFirst" : "SlabHas") " u" n " sites" n " octets" n ")"
    }
    if (apply=="os") {
        print "  (book : FlBook " expr ")"
        print "  (cuts : DjLeaf " expr ")"
        print "  (grammar : VrExtent " expr ")"
        print "  (kernel : forall (a : Slab), GePort a -> WholeKernel a)"
        print "  (reset : forall (a : Slab), GePort a -> RxPrepared a)"
        print "  (entry : forall (a : Slab), GePort a -> EfStarted a)"
        print "  (dispatch : forall (a : Slab), GePort a -> EwInstalled a -> WdInstalled a)"
        print "  (bare : forall (a : Slab), GePort a -> VrExtent a -> VrInstalled a)"
        print "  (range : forall (a : Slab), GePort a -> PjLeaf a -> PjInstalled a)"
        print "  (guard : forall (a : Slab), GePort a -> BnLeaf a -> PjInstalled a -> WdInstalled a -> BtInstalled a)"
        for (i=1;i<=count;i++) args=args " u" start[i]
        for (i=1;i<=count;i++) args=args " m" start[i]
        print "  (chart : forall (a : Slab), GePort a -> TpLeaf a -> BnLeaf a -> PjInstalled a -> TcInstalled a)"
        print "  (trail : forall (a : Slab), GePort a -> TcInstalled a -> WdInstalled a -> BtInstalled a -> TrInstalled a)"
        print "  (fleet : forall (a : Slab), GePort a -> FlLeaf a -> FlInstalled a)"
        print "  (flight : forall (a : Slab), GePort a -> FlInstalled a -> TrInstalled a -> FbInstalled a)"
        print "  (crate : forall (a : Slab), GePort a -> DjLeaf a -> DjPrepared a)"
        print "  (dock : forall (a : Slab), GePort a -> DjLeaf a -> TpLeaf a -> DjPrepared a -> DjInstalled a)"
        print "  (draw : forall (a : Slab), GePort a -> DjInstalled a -> FbInstalled a -> DrInstalled a)"
        print "  (bridge : forall (a : Slab), GePort a -> EfStarted a -> WdInstalled a -> WkBegan a)"
        print "  : WholeOS " expr " :="
        print "  publishedOS " expr " (admittedPort" args ")"
        print "    book cuts grammar kernel reset entry dispatch bare range guard chart trail fleet flight crate dock draw bridge"
        exit
    }
    if (apply) {
        print "  : " result " " expr " :="
        printf "  %s %s (admittedPort",via,expr
        for (i=1;i<=count;i++) printf " u%s",start[i]
        for (i=1;i<=count;i++) printf " m%s",start[i]
        print ")"
        exit
    }
    if (image) {
        print "  : GePort " expr " :="
        printf "  gePack (imWhole0"
    } else if (loans) {
        print "  : LyInstalled " expr " :="
        print "  lyAdmit (" body ")"
        exit
    } else {
        print "  : KernelAdmission " expr " (alLit 0x10000c) :="
        printf "  kiAdmit (imWhole0"
    }
    for (i=1;i<=count;i++) printf " u%s",start[i]
    if (image) printf " (geFirstSize m0)"
    for (i=(image?2:1);i<=count;i++) printf " m%s",start[i]
    if (image) print ") geExtent\n    " entry(1,count)
    else print ") fitEnd"
}
