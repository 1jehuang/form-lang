# Independent inventory. Derive the page starts, sizes and order from the
# validated site map, NOT the quoted proof files or their logs. Neither
# proof cuts nor file cuts are allowed to split an ordinary source row.
function fail(s) {
    print "image coverage: " s > "/dev/stderr"
    failed=1; exit 1
}
function small(n) {
    if (n<0 || n>510) fail("unbounded page")
    return n<256 ? sprintf("ib%02x",n) : sprintf("(add ibff ib%02x)",n-255)
}
function grow(prefix,term) { return prefix ? "(add " prefix " " term ")" : term }
# Scalable cut rule. Each input is a distinct variable, including when two
# units have equal dimensions. The conclusion fixes the concatenation order
# independently of the proof. The leaves have already proved exactly these
# interfaces, with concrete bodies. No opaque declarations or cached axioms.
function tree(op,prefix,l,r,   mid) {
    if (l==r) return prefix start[l]
    mid=int((l+r)/2)
    return "(" op " " tree(op,prefix,l,mid) " " tree(op,prefix,mid+1,r) ")"
}
function assemble(   f,i,n) {
    if (files==1) return
    f="BoundWhole.form"; print f > "units"
    print "import SystemAssembly" > f
    for (i=1;i<=files;i+=24) print "import BoundSize" i > f
    printf "theorem imWhole0 (" > f
    for (i=1;i<=files;i++) printf "u%s ",start[i] > f
    print ": Slab)" > f
    for (i=1;i<=files;i++) {
        n=start[i]
        print "  (m" n " : SlabHas u" n " sites" n " octets" n ")" > f
    }
    print "  : SlabDone " tree("slabPair","u",1,files) > f
    print "    " tree("add","sites",1,files) > f
    print "    " tree("add","octets",1,files) " :=" > f
    print "  slabFinish " tree("slabMerge","m",1,files) > f
    close(f); print "imWhole0"
}
function finish(   args,tail,tag) {
    print "imReady" first
    print "def sites" first " : Nat := " ks > sizes
    print "def octets" first " : Nat := " ns > sizes
    printf "%s",checks > unitFile
    args=(last==first ? "imPage" last " imPlan" last " imText" last " imFields" last : "imImage" last " imOps" last " imSeq" last " imInputs" last)
    tail="imBlock" first " sites" first " octets" first
    print "def imBlock" first " : Slab := slab " args > unitFile
    print "theorem imPort" first " : SlabHas " tail " := " proof > unitFile
    tag=(files==1 ? "imWhole" : "imDone") first
    print "theorem " tag " : SlabDone " tail " := slabFinish imPort" first > unitFile
    print "imBlock" first; print "imPort" first; print tag
    close(unitFile)
}
function demand(   i,n,k,v,args) {
    n=sites-used
    if (unit[nextFile+1]=="BoundPage" n ".form") {
        if (nextFile) finish()
        first=n; start[++nextFile]=n
        if (nextFile%24==1) {
            if (sizes) close(sizes)
            sizes="BoundSize" nextFile ".form"; print "import SystemEncoding" > sizes
        }
        unitFile="BoundUnit" n ".form"; print unitFile > "units"
        print "import BoundPage" n > unitFile
        print "import SystemAssembly" > unitFile
        print "import " substr(sizes,1,length(sizes)-5) > unitFile
        checks=ks=ns=proof=""
    } else if (!nextFile) fail("missing first page")
    for (i=1;i<=required;i++) print "im" names[i] n
    if (first!=n) for (i=1;i<=joint;i++) print "im" joined[i] n
    # Check actual counts on small terms. For large units compose these
    # equations instead of normalizing a unary length for the entire ELF.
    k=small(used); v=small(bytes); ks=grow(ks,k); ns=grow(ns,v)
    args="imPage" n " imPlan" n " imText" n
    checks=checks "theorem extent" n " : SlabHas (slab " args " imFields" n ") " k " " v " := and_intro (scSpan " args " " k " " v " imReceipt" n " (refl Nat " k ") (refl Nat " v ")) imProduce" n "\n"
    if (first==n) proof="extent" n
    else {
        # Follow the concrete quote's left fold. Expose each step once so
        # the checker need not reduce a nest of projections on an entire unit.
        args="imImage" n " imOps" n " imSeq" n " imInputs" n
        checks=checks "theorem extentPart" n " : SlabHas (slab " args ") " ks " " ns " := slabMerge " proof " extent" n "\n"
        proof="extentPart" n
    }
    last=n; used=bytes=0
}
BEGIN {
    required=split("Page Text Plan Bytes Match Fields Produce Receipt Program Compile Link Tape Run Account Resume Protect Direct Visible",names)
    joint=split("Image Ops Seq Inputs Join",joined)
}
FILENAME==ARGV[1] {
    if ($0 !~ /^BoundPage[0-9]+\.form$/) fail("invalid proof file")
    unit[++files]=$0
    next
}
FNR==1 { if ($1!="form-model" || $2!=1) fail("missing header"); next }
FNR==2 { if ($1!="text") fail("missing text"); count=$5; size=$3; next }
{
    if ($1!="site" || NF!=10 || $2!=sites+0 || $8 !~ /^[0-9a-f]+$/ || length($8)%2 || length($8)>30) fail("invalid site")
    key=$9 SUBSEP $10
    # The stable cut before the masks window is still a source-row edge.
    startMasks=($9=="stackVector" && $10==12)
    if (used && (used>=32 || bytes>=150 || startMasks) && (key!=prior || $9=="@raw")) demand()
    sites++; used++; bytes+=length($8)/2; total+=length($8)/2; prior=key
}
END {
    if (failed) exit 1
    if (!used || sites!=count || total!=size) fail("incomplete image")
    demand()
    if (nextFile!=files) fail("unordered or unused proof file")
    finish(); close(sizes); assemble()
}
