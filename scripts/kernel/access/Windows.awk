# Build one balanced proof of the executable windows. The input sizes
# are hints; the native checker compares them with the quoted Form trees.
function fail() {
    failed=1
    print "kernel windows: malformed inventory at " FILENAME ":" FNR > "/dev/stderr"
    exit 1
}
function want(id,name,k,d) { tag[id]=name; step[id]=k; offset[id]=d }
BEGIN {
    want(402,"Raw",0,0)
    want(862,"Boot",126,513)
    want(5688,"Limit",265,985)
    want(6154,"Fill",0,0)
    want(7542,"Pages",330,1413)
    want(8016,"Ok",53,217)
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
# Factor closed measurements out of the dock body. Keep the same
# balanced add tree as slabMerge, with one theorem per distinct range.
function total(what,l,r,    m) {
    if (l==r) return what ids[l]
    m=int((l+r)/2)
    return "(add " total(what,l,m) " " total(what,m+1,r) ")"
}
function aggregate(what,l,r,    k) {
    if (mode!="dock" || r-l<15) return sizes(what,l,r)
    k="dk" what l "to" r
    if (!(k in seen)) {
        print "theorem " k " : Eq Nat " total(what,l,r) " (val " bits(dim(what,l,r)) ") := " sizes(what,l,r)
        seen[k]=1
    }
    return k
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
# Earlier entry and endpoint cuts remain required. Project them out
# of the larger checked unit claims, never out of a second code tree.
function prior(id) {
    if (id==5688) return "(@and_left (PjSection u5688) (TpWithin u5688 (alLit 0x1638) (alLit 0x6132) TkSlice) cut5688)"
    if (id==7542) return "(@and_left (BnPages u7542) (TpWithin u7542 (alLit 0x1d76) (alLit 0x806a) TpLoop) w7542)"
    return "w" id
}
# Several paths share most of the image. Keep the result type explicit
# for native binding, but name the large joins once inside the proof.
function shared(l,r,    m,k,a,b) {
    if (r-l<15) return tree(l,r)
    k="join" l "to" r
    if (!(k in seen)) {
        m=int((l+r)/2)
        a=shared(l,m); b=shared(m+1,r)
        lets=lets "  let " k " := slabPair " a " " b ";\n"
        seen[k]=1
    }
    return k
}
function chart(id,    f) {
    if (id==6154) f="cut6154"
    else if (id==5688 || id==7542) f=substr(prior(id),1)
    else fail()
    sub(/@and_left/,"@and_right",f)
    return "(" f " (slabImage " shared(1,n) ") " (id==7542 ? locate(id,1,n,2) : "outer" id) ")"
}
function locate(id,l,r,side,   j,m,k,d,x,y,prev,part,mark,width) {
    j=pos[id]
    if (j<l || j>r) fail()
    if (l==r) {
        if (side==2) return "(tpEmpty (slabImage u" id "))"
        if (id!=7542 && id!=8016) return prior(id)
        return "(@and_" (side?"right":"left") " (Ew" tag[id] " u" id ") (" (id==7542?"BnIn":"BnEnd") " u" id ") " prior(id) ")"
    }
    m=int((l+r)/2)
    part=(id==5688 ? "pjTail5953" : "ew" tag[id])
    mark=step[id]; width=offset[id]
    if (side==2) {part="(slabImage u" id ")";mark=0;width=0}
    else if (side) {
        if (id==7542) {part="bnRest7879"; mark=337; width=1434}
        else if (id==8016) {part="bnRest8063"; mark=47; width=194}
        else fail()
    }
    k=dim("sites",l,j-1)+mark
    d=dim("octets",l,j-1)+width
    if (j<=m) return "(ewFirst " shared(l,m) " " shared(m+1,r) " " part " " lit(k) " " lit(d) " " locate(id,l,m,side) ")"
    x=dim("sites",m+1,j-1)+mark
    y=dim("octets",m+1,j-1)+width
    prev=locate(id,m+1,r,side)
    return "(ewGrow " shared(l,m) " " shared(m+1,r) " " part " " spans(l,m) " " bits(x) " " bits(y) " " prev " " bits(k) " " bits(d) " (geeJoin " bits(k) " " aggregate("sites",l,m) " (refl Nat (val " bits(x) ")) decide) (geeJoin " bits(d) " " aggregate("octets",l,m) " (refl Nat (val " bits(y) ")) decide))"
}
# Keep the helper receipts separate from the earlier window proofs to
# limit the size of each native frame. The single tree, slab order and
# measurements are shared by both applications in Bind.
function dock(    i,id,image,k,s) {
    ticket[0]="WzRaw"; ticket[402]="WzHeap"; ticket[5254]="DjMasks"; ticket[5688]="WzCall"; ticket[6154]="DjPolicy"; ticket[101916]="WzRam"
    print "theorem djLeaf (s : Slab) (a : DjSlice (slabImage s)) (b : DjModes (slabImage s))"
    print "    (c : DjBuild (slabImage s)) (d : DjWrite (slabImage s)) : DjLeaf s := and_intro a (and_intro b (and_intro c d))"
    print "theorem wzLeaf (s : Slab) (z : ZzSlice (slabImage s)) (a : WzBoth (slabImage s)) (b : DjModes (slabImage s))"
    print "    (c : WzFill (slabImage s)) (d : DjWrite (slabImage s)) (e : WzBank (slabImage s)) (f : WzLast (slabImage s)) : WzLeaf s :="
    print "  let i := slabImage s;"
    print "  let bank := wzChain i e f;"
    print "  and_intro (djLeaf s (@and_left (DjSlice i) (WzPair i) a) b (@and_intro (RdmSlice i) (DaSlice i) (@and_left (RdmSlice i) (UkSlice i) c) (@and_left (DaSlice i) (And (WzHead i) (XtSlice i)) bank)) d)"
    print "    (and_intro z (and_intro (@and_right (DjSlice i) (WzPair i) a) (and_intro (@and_right (RdmSlice i) (UkSlice i) c) (@and_right (DaSlice i) (And (WzHead i) (XtSlice i)) bank))))"
    image=shared(1,n)
    for (i=1;i<=n;i++) {
        id=ids[i]
        if (!(id in ticket)) continue
        s=s "\n    (w" id " (slabImage " image ") " locate(id,1,n,2) ")"
        k++
        # Keep the second authority separate, at the same physical position.
        if (id==101916) {
            s=s "\n    (w101916Tail (slabImage " image ") " locate(id,1,n,2) ")"
            k++
        }
    }
    if (k!=7) fail()
    printf "theorem admittedDock ("
    for (i=1;i<=n;i++) printf "u%s ",ids[i]
    print ": Slab)"
    for (i=1;i<=n;i++) {
        id=ids[i]
        print "  (m" id " : " (i==1?"GeFirst":"SlabHas") " u" id " sites" id " octets" id ")"
    }
    for (i=1;i<=n;i++) {
        id=ids[i]
        if (!(id in ticket)) continue
        print "  (w" id " : " ticket[id] " u" id ")"
        if (id==101916) print "  (w101916Tail : WzTail u101916)"
    }
    print "  : WzLeaf " tree(1,n) " :="
    printf "%s",lets
    print "  wzLeaf " image s
}
END {
    if (failed) exit 1
    if (!whole || n!=268) fail()
    print "import GlobalPort\nimport " (mode=="dock" ? "WashBook" : "FleetBook") "\nimport ChartNest\nimport WindowLocal\nimport ElfExtent"
    print "theorem ewGrow {k n : Nat} (a b : Slab) (x : SeImage) (span : SlabHas a k n) (j d : N) (h : EwSlice (slabImage b) x (val j) (val d)) (u v : N)"
    print "    (p : Eq Nat (add k (val j)) (val u)) (q : Eq Nat (add n (val d)) (val v)) : EwSlice (slabImage (slabPair a b)) x (val u) (val v) :="
    print "  ewFix (ewDrop a b x k n (val j) (val d) span h) (val u) (val v) p q"
    if (mode=="dock") {
        dock()
        exit
    }
    if (mode!="") fail()
    print "theorem tpJoin (s : Slab) (book : BnBook s) (walk : TkSlice (slabImage s)) (fill : TfSlice (slabImage s)) (loop : TpLoop (slabImage s)) : TpBook s :="
    print "  and_intro book (and_intro (and_intro walk fill) loop)"
    print "theorem flJoin (s : Slab) (book : BnBook s) (walk : TkSlice (slabImage s)) (fill : TfSlice (slabImage s)) (loop : TpLoop (slabImage s))"
    print "    (raw : FlSlice (slabImage s)) (body : FlWindow (slabImage s)) (tail : FeSlice (slabImage s)) : FlBook s :="
    print "  let i := slabImage s; let rest := And (RfSlice i) (RuSlice i);"
    print "  let path := @and_right (SnSlice i) (And (RnSlice i) rest) loop;"
    print "  and_intro (tpJoin s book walk fill loop) (and_intro raw (and_intro body (and_intro tail (@and_left (RnSlice i) rest path))))"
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
        print "  (w" id " : " (id==862 ? "EwBoot" : id==402 ? "FlRaw" : id==5688 ? "FlWalk" : id==6154 ? "FlFill" : id==8016 ? "BnOk" : "Tp" tag[id]) " u" id ")"
        if (id!=6154 && id!=402) proof[tag[id]]=locate(id,1,n,0)
    }
    print "  : FlBook " tree(1,n) " :="
    image=shared(1,n)
    path=locate(402,1,n,2); left=locate(5688,1,n,2); right=locate(6154,1,n,2)
    printf "%s",lets
    print "  let outer5688 := " left ";"
    print "  let outer6154 := " right ";"
    print "  let cut5688 := @and_left (TpWalk u5688) (TpWithin u5688 (alLit 0x1638) (alLit 0x6132) FlWindow) w5688;"
    print "  let cut6154 := @and_left (TpFill u6154) (TpWithin u6154 (alLit 0x180a) (alLit 0x6855) FeSlice) w6154;"
    print "  flJoin " image " (and_intro (and_intro (and_intro " proof["Boot"] "\n    (and_intro " proof["Pages"] "\n      " proof["Ok"] "))\n    " proof["Limit"] ")"
    print "    (and_intro " locate(7542,1,n,1) "\n      " locate(8016,1,n,1) "))"
    print "    " chart(5688) "\n    " chart(6154) "\n    " chart(7542)
    print "    (w402 (slabImage " image ") " path ")"
    print "    (@and_right (TpWalk u5688) (TpWithin u5688 (alLit 0x1638) (alLit 0x6132) FlWindow) w5688 (slabImage " image ") outer5688)"
    print "    (@and_right (TpFill u6154) (TpWithin u6154 (alLit 0x180a) (alLit 0x6855) FeSlice) w6154 (slabImage " image ") outer6154)"
}
