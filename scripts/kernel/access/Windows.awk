# Build one balanced proof of the executable windows. The input sizes
# are hints; the native checker compares them with the quoted Form trees.
function fail() {
    failed=1
    print "kernel windows: malformed inventory at " FILENAME ":" FNR > "/dev/stderr"
    exit 1
}
function want(id,name,k,d) { tag[id]=name; step[id]=k; offset[id]=d }
BEGIN {
    want(862,"Boot",126,513)
    want(5643,"Limit",265,985)
    want(7494,"Pages",342,1455)
    want(7963,"Ok",70,283)
}
FILENAME==ARGV[1] {
    if (whole) fail()
    if ($0=="BoundWhole.form") { whole=1; next }
    if ($0!~/^BoundUnit(0|[1-9][0-9]*)[.]form$/) fail()
    id=substr($0,10,length($0)-14)
    if (n ? id+0<=ids[n]+0 : id!="0") fail()
    ids[++n]=id; pos[id]=n
    next
}
function digit(c) { return index("0123456789abcdef",c)-1 }
$1=="def" && $2~/^(sites|octets)/ {
    id=$2; sub(/^(sites|octets)/,"",id)
    if (!(id in pos) || ($2 in size)) fail()
    for (j=6;j<=NF;j++) {
        if ($j=="(add") continue
        if ($j!~/^ib[0-9a-f][0-9a-f]\)*$/) fail()
        size[$2]+=16*digit(substr($j,3,1))+digit(substr($j,4,1))
    }
}
function dim(what,l,r,    sum,i) {
    for (i=l;i<=r;i++) {
        if (!((what ids[i]) in size)) fail()
        sum+=size[what ids[i]]
    }
    return sum+0
}
function lit(x) { return sprintf("(alLit 0x%x)",x) }
function bits(x) { return sprintf("(alBits 0x%x)",x) }
function tree(l,r,    m) {
    if (l==r) return "u" ids[l]
    m=int((l+r)/2)
    return "(slabPair " tree(l,m) " " tree(m+1,r) ")"
}
function spans(l,r,   m) {
    if (l==r) return l==1?"(geFirstSize m0)":"m" ids[l]
    m=int((l+r)/2)
    return "(slabMerge " spans(l,m) " " spans(m+1,r) ")"
}
function sizes(what,l,r,    m,v) {
    v=bits(dim(what,l,r))
    if (l==r) return "(geLeaf " what ids[l] " " v " decide)"
    m=int((l+r)/2)
    return "(geeJoin " v " " sizes(what,l,m) " " sizes(what,m+1,r) " decide)"
}
function locate(id,l,r,side,   j,m,k,d,x,y,prev,part,mark,width) {
    j=pos[id]
    if (j<l || j>r) fail()
    if (l==r) {
        if (id!=7494 && id!=7963) return "w" id
        return "(@and_" (side?"right":"left") " (Ew" tag[id] " u" id ") (" (id==7494?"BnIn":"BnEnd") " u" id ") w" id ")"
    }
    m=int((l+r)/2)
    part=(id==5643 ? "pjTail5908" : "ew" tag[id])
    mark=step[id]; width=offset[id]
    if (side) {
        if (id==7494) {part="bnRest7843"; mark=349; width=1476}
        else if (id==7963) {part="bnRest8027"; mark=64; width=260}
        else fail()
    }
    k=dim("sites",l,j-1)+mark
    d=dim("octets",l,j-1)+width
    if (j<=m) return "(ewFirst " tree(l,m) " " tree(m+1,r) " " part " " lit(k) " " lit(d) " " locate(id,l,m,side) ")"
    x=dim("sites",m+1,j-1)+mark
    y=dim("octets",m+1,j-1)+width
    prev=locate(id,m+1,r,side)
    return "(ewGrow " tree(l,m) " " tree(m+1,r) " " part " " spans(l,m) " " bits(x) " " bits(y) " " prev " " bits(k) " " bits(d) " (geeJoin " bits(k) " " sizes("sites",l,m) " (refl Nat (val " bits(x) ")) decide) (geeJoin " bits(d) " " sizes("octets",l,m) " (refl Nat (val " bits(y) ")) decide))"
}
END {
    if (failed) exit 1
    if (!whole || n!=254) fail()
    print "import GlobalPort\nimport ByteBook\nimport WindowLocal\nimport ElfExtent"
    print "theorem ewGrow {k n : Nat} (a b : Slab) (x : SeImage) (span : SlabHas a k n) (j d : N) (h : EwSlice (slabImage b) x (val j) (val d)) (u v : N)"
    print "    (p : Eq Nat (add k (val j)) (val u)) (q : Eq Nat (add n (val d)) (val v)) : EwSlice (slabImage (slabPair a b)) x (val u) (val v) :="
    print "  ewFix (ewDrop a b x k n (val j) (val d) span h) (val u) (val v) p q"
    printf "theorem admittedWindows ("
    for (i=1;i<=n;i++) printf "u%s ",ids[i]
    print ": Slab)"
    for (i=1;i<=n;i++) {
        id=ids[i]
        print "  (m" id " : " (i==1?"GeFirst":"SlabHas") " u" id " sites" id " octets" id ")"
    }
    for (i=1;i<=n;i++) {
        id=ids[i]
        if (!(id in tag)) continue
        print "  (w" id " : " (id==5643 ? "PjSection" : id==862 ? "EwBoot" : "Bn" tag[id]) " u" id ")"
        proof[tag[id]]=locate(id,1,n,0)
    }
    print "  : BnBook " tree(1,n) " :="
    print "  and_intro (and_intro (and_intro " proof["Boot"] "\n    (and_intro " proof["Pages"] "\n      " proof["Ok"] "))\n    " proof["Limit"] ")"
    print "    (and_intro " locate(7494,1,n,1) "\n      " locate(7963,1,n,1) ")"
}
