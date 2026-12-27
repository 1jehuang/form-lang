# Additional closed providers for the Linux launcher. Rename generated
# coordinates, not canonical instruction, recipe or byte constructors.
# Input: units, the bound host model, and the fresh QuoteModel output.
function fail(s) { bad=1; print "kernel launcher: " s > "/dev/stderr"; exit 1 }
function hex(s,   n,j) {
    if (s !~ /^[a-f0-9]+$/ || length(s)>8) fail("bad address")
    for (j=1;j<=length(s);j++) n=n*16+index("0123456789abcdef",substr(s,j,1))-1
    return n
}
function lit(x) { return x<256 ? sprintf("ib%02x",x) : sprintf("(alLit 0x%x)",x) }
# Prove totals by adding the *same* successive page lengths that
# appear in the translation validator. Binary numerals keep equality
# transport small even for the largest global byte positions.
function num(m) { return m ? "(n" (m%2) " " num(int(m/2)) ")" : "nz" }
function nat(m) { return "(val " num(m) ")" }
function vec(k,d) { return num(k) " " num(d) }
function spans(k,d) { return nat(k) " " nat(d) }
function lineOf(x,y,bytes) { return bytes ? ip[y]-ip[x] : y-x }
function total(u,r,bytes,    p,q,z,l,y,b,v,t,a) {
    for (p=u;p<r;p=q) {
        if (!(p in endPage)) fail("bad page range " p)
        q=endPage[p]; if (q>r) q=r
        y=lineOf(u,p,bytes); b=lineOf(p,q,bytes)
        if (b<=0 || b>=256) fail("page scale")
        v=lit(b); a="(refl Nat " v ")"
        if (p==u) {z=a;l=v;continue}
        t="lm" (bytes?"Len":"Num") q
        if (!(t in issued)) {
            issued[t]=1
            print "theorem " t " : Eq Nat (add " l " " v ") " nat(y+b) " :=" > file
            print "  @lmAdd " l " " v " " vec(y,b) " " z " " a " " num(y+b) " decide" > file
        }
        z=t; l="(add " l " " v ")"
    }
    return z
}
function app(x,y) { return "(seAppend " x " " y ")" }
function renameQuote(line) {
    sub(/^import Bound/,"import Host",line)
    gsub(/\<(im[A-Z][A-Za-z0-9]*|extent(Part)?[0-9]+|sites[0-9]+|octets[0-9]+)\>/,"H&",line)
    return line
}
function sites(p,line,   q,t,k,s,x,j) {
    sub(/^def HimPage[0-9]+ : SeImage := /,"",line)
    k=split(line,t,/sePush /)-1
    if (!k || t[1]!="" || p!=stop) fail("page start " p)
    for (j=1;j<=k;j++) {
        x=p+j-1; s=t[j+1]
        if (j==k) {
            if (!sub(/ \(seEnd\)+$/,"",s)) fail("page tail " p)
        } else if (!sub(/ \($/,"",s)) fail("page element " x)
        if (p>=7223 && p<8139) {part[x]=s; page[x]=p}
    }
    stop=p+k
    endPage[p]=stop
}
function view(l,r,   i,v) {
    v="seEnd"
    for (i=r-1;i>=l;i--) {
        if (!(i in part)) fail("missing selected site " i)
        v="(sePush " part[i] " " v ")"
    }
    return v
}
function run(l,r,   i) {
    for(i=r-1;i>=l;i--) {
        print "def lmOp" i " : SeSite := " part[i] > slice
        print "def lmSeq" i " : SeImage := sePush lmOp" i " " rest(i,r) > slice
    }
}
function rest(i,r) { return i+1<r?"lmSeq" (i+1):"seEnd" }
function tail(l,r,   p,t,j) {
    if (l==r) return "seEnd"
    t="seEnd";p=page[r-1]
    for (j=r;j>l;j=p) {
        p=page[j-1]
        t=app(p>=l && endPage[p]==j ? "HimPage" p : view(p>=l?p:l,j),t)
    }
    return t
}
function point(x,u) { return spans(x-u,ip[x]-ip[u]) }
function cut(u,x,r,   n,j,a,d,t,b) {
    n="lmSeq" x;j=point(x,u);a="lmBefore" x;d="lmAfter" x
    if (x==7664) {
        print "def " a " : SeImage := " view(7651,x) > file
        print "theorem lmInner : EwSlice HimPage7651 " n " " point(x,7651) " :=" > file
        print "  ewHere HimPage7651 " n " " a " seEnd " point(x,7651) > file
        print "    (refl SeImage HimPage7651) (refl Nat " lit(x-7651) ") (refl Nat " lit(ip[x]-ip[7651]) ")" > file
        t=total(u,x,0);b=total(u,x,1)
        print "theorem lmPiece" x " : EwSlice (slabImage HimBlock" u ") " n " " j " :=" > file
        print "  ewFix (ewBefore HextentPart7617 HimPage7651 " n " ib0d ib3d lmInner) " j " " t " " b > file
        return
    }
    print "def " a " : SeImage := " tail(u,x) > file
    print "def " d " : SeImage := " tail(r,limit[u]) > file
    print "theorem lmPiece" x " : EwSlice (slabImage HimBlock" u ") " n " " j " :=" > file
    print "  ewHere (slabImage HimBlock" u ") " n " " a " " d " " j > file
    print "    (refl SeImage (slabImage HimBlock" u ")) (refl Nat " lit(x-u) ") (refl Nat " lit(ip[x]-ip[u]) ")" > file
}
function unit(u,   h,size,name,stage,fld,j,k,d,cn,ln,ms,ls) {
    k=limit[u]-u; d=ip[limit[u]]-ip[u]
    h="HimBlock" u;size="SlabHas h " spans(k,d)
    name="LmSlot" u
    stage="import HostUnit" u
    file="HostProof" u ".form"
    print stage > file
    print "import HostSlots" > file
    print "import LaunchSizes" > file
    cn=total(u,limit[u],0);ln=total(u,limit[u],1)
    j="(lmSizes HimPort" u " " vec(k,d) " " cn " " ln ")"
    if (u==7223) {
        cut(u,7260,7264); cut(u,7664,7685)
        fld="And (EwSlice (slabImage h) lmSeq7260 " point(7260,u) ") (EwSlice (slabImage h) lmSeq7664 " point(7664,u) ")"
        j="and_intro " j " (and_intro lmPiece7260 lmPiece7664)"
    } else if (u==7685) {
        cut(u,7685,7718)
        fld="EwSlice (slabImage h) lmSeq7685 zero zero"
        j="and_intro " j " lmPiece7685"
    }
    if (fld!="") {
        print "def LmPart" u " (h : Slab) : Prop := " fld > types
        ms="(" size ") (LmPart" u " h)"
        size="And (" size ") (LmPart" u " h)"
    }
    print "def " name " (h : Slab) : Prop := " size > types
    if (ms!="") {
        ls=" (h : Slab) (m : " name " h) : "
        print "theorem lmSize" u ls "SlabHas h " spans(k,d) " := @and_left " ms " m" > types
        print "theorem lmPart" u ls "LmPart" u " h := @and_right " ms " m" > types
        if (u==7223) {
            print "theorem lmEarly" ls "EwSlice (slabImage h) lmSeq7260 " point(7260,u) " := @and_left " substr(fld,5) " (lmPart7223 h m)" > types
            print "theorem lmLate" ls "EwSlice (slabImage h) lmSeq7664 " point(7664,u) " := @and_right " substr(fld,5) " (lmPart7223 h m)" > types
        }
    }
    print "theorem lmUnit" u " : " name " " h " := " j > file
    close(file)
}
function tree(l,r,   m) {
    if (l==r) return "u" id[l]
    m=int((l+r)/2)
    return "(slabPair " tree(l,m) " " tree(m+1,r) ")"
}
function pos(l,t) { return vec(t-id[l],ip[t]-ip[id[l]]) }
function all(l,r) { return pos(l,limit[id[r]]) }
function sizeProof(l,r,   a,b,m,x) {
    if (l==r) {
        x="m" id[l]
        return id[l]==7223 || id[l]==7685 ? "(lmSize" id[l] " u" id[l] " " x ")" : x
    }
    m=int((l+r)/2)
    a=sizeProof(l,m); b=sizeProof(m+1,r)
    return "(lmMerge " tree(l,m) " " tree(m+1,r) " " all(l,m) " " all(m+1,r) " " all(l,r) " " a "\n      " b " decide decide)"
}
# Both the ordinal and the byte origin are relative to the left edge
# of the very same subtree. Move the measured split along the path.
function lift(l,r,t,    m,a,b,v,seq) {
    if (l==r) {
        if (id[l]>t || t>=limit[id[l]]) fail("missing interval")
        if (t==7685) return "(lmPart7685 u7685 m7685)"
        return "(lm" (t==7260?"Early":"Late") " u7223 m7223)"
    }
    m=int((l+r)/2)
    a=tree(l,m); b=tree(m+1,r); seq="lmSeq" t
    if (t<id[m+1]) {
        v=lift(l,m,t)
        return "(ewFirst " a " " b " " seq " " spans(t-id[l],ip[t]-ip[id[l]]) " " v ")"
    }
    v=lift(m+1,r,t)
    return "(lmShift " a " " b " " seq " " all(l,m) " " pos(m+1,t) " " pos(l,t) "\n      " sizeProof(l,m) " " v " decide decide)"
}
function seated(t,    proof) {
    proof="(lmSeat i lmSeq" t " " pos(1,t) " " num(ip[t]) "\n      " lift(1,n,t) " decide)"
    if (t==7685) proof="(lmOpen i lmSeq7685 " lit(ip[t]) " " proof ")"
    return proof
}
function whole(   k,a,x,j) {
    k="HostCuts.form"
    print "import HostSelected\nimport LaunchBase\nimport SystemAssembly" > k
    print "def LmCuts (i : SeImage) : Prop :=" > k
    print "  And (LhWindow i lmSeq7260 (alLit 0x1c5c) (alLit 0x408e09))" > k
    print "    (And (LhWindow i lmSeq7664 lhQ (alLit 0x409476))" > k
    print "         (LhWindow i lmSeq7685 (add lhQ ib15) (alLit 0x4094d0)))" > k
    print "def LmHost (h : Slab) : Prop := forall (P : Prop)," > k
    print "  (forall (k n : Nat), SlabDone h k n -> LmCuts (slabImage h) -> P) -> P" > k
    close(k)
    k="HostLink.form"
    print "import HostSlots\nimport HostCuts\nimport LaunchShift\nimport LaunchMerge\nimport LaunchSeat\nimport LaunchSlot" > k
    for (j=1;j<=n;j++) a=a "u" id[j] " "
    print "theorem admittedHost (" a ": Slab)" > k
    for (j=1;j<=n;j++) print "  (m" id[j] " : LmSlot" id[j] " u" id[j] ")" > k
    x=tree(1,n)
    print "  : LmHost " x " :=" > k
    print "  let h := " x ";" > k
    print "  let i := slabImage h;" > k
    print "  fun (P : Prop) (use : forall (k n : Nat), SlabDone h k n -> LmCuts i -> P) =>" > k
    print "    use " spans(rows,len) " (@slabFinish h " spans(rows,len) " " sizeProof(1,n) ")" > k
    print "      (and_intro " seated(7260) "\n        (and_intro " seated(7664) "\n          " seated(7685) "))" > k
    close(k)
}
# Authenticate all three starts, then advance through the actual encoded
# instruction widths. A target is resolved from the *predecessor*, so the
# proof does not assume the last site of a cut has a following byte.
function idx(t) {
    if (t==7260) return "(alLit 0x1c5c)"
    if (t<7264) return t==7261?"lhRaw":"(add lhRaw " lit(t-7261) ")"
    return t==7664?"lhQ":"(add lhQ " lit(t-7664) ")"
}
function window(t) { return "(LhWindow i lmSeq" t " " idx(t) " " lit(ip[t]) ")" }
function getCut(t,    a,b,c,d,p) {
    a=window(7260); b=window(7664); c=window(7685); d="(And " b " " c ")"
    p=" " a " " d " h)"
    if (t==7260) return "(@and_left" p
    return "(@and_" (t==7664?"left":"right") " " b " " c " (@and_right" p ")"
}
function trip(t) {return idx(t) " " lit(ip[t]) " " lit(ip[t+1])}
function args(t,r) {return "i lmOp" t " " rest(t,r) " " trip(t)}
function ask(t) { return "(lmLoc" t " i h)" }
function jump(t,r,    u,proof) {
    u=t+1
    proof="(lhTarget i lmOp" t " lmOp" u " " rest(u,r) " " trip(t) " " ask(t) " (le_zero " lit(ip[u]-ip[t]-1) "))"
    if (u==7261) proof="lmDest i " lit(ip[u]) " " proof
    print "theorem lmJump" u " (i : SeImage) (h : LmCuts i) : LhJump i " idx(u) " " lit(ip[u]) " :=" > path
    print "  " proof > path
}
function walk(l,r,    t,a,b,w,s,x) {
    for (t=l;t<r && t<7717;t++) {
        a=ip[t]; b=ip[t+1]; x=rest(t,r)
        if (t==l) w=getCut(t)
        else {
            w="(lhNext " args(t-1,r) " " ask(t-1) ")"
            if (t==7261) w="(lmRaw i lmSeq7261 " lit(a) " " w ")"
        }
        s="lmOp" t
        print "theorem lmLoc" t " (i : SeImage) (h : LmCuts i) : LhLoc " args(t,r) " :=" > path
        print "  @and_intro " window(t) " (Eq Nat (siCount " lit(a) " (seBytes " s ")) " lit(b) ")" > path
        print "    " w > path
        print "    (jyWidth " s " " vec(a,b-a) " " num(b) " (refl Nat " lit(b-a) ") decide)" > path
        if (t==7260 || t==7674 || t==7716) jump(t,r)
        if (t!=7260 && t<=7712) {
            print "theorem lmAt" t " (i : SeImage) (h : LmCuts i) : LhPlaced i " s " " trip(t) " :=" > path
            print "  lhGet " args(t,r) " " ask(t) > path
        }
    }
}
function at(t) {return "(lmAt" t " i h)"}
# Associate pc offsets by the instruction groups in LodBook.
function plus(p,t) { return t==0?p:(t==1?"(succ " p ")":"(add " p " " lit(t) ")") }
function pcOf(q,t,    g) {
    if (t<7675) return plus(q,t-7664)
    g=(t<7682?7675:t<7689?7682:t<7692?7689:t<7696?7692:t<7710?7696:7710)
    return plus(plus(plus(q,11),g-7675),t-g)
}
function ordinary(t,   r,v,f,p,g,u,fn,a) {
    if (op[t]!~/^[a-zA-Z0-9]$/) fail("not an ordinary loader site")
    g="so_" op[t]; r=hex(field[t]); v=lit(r)
    f="i lmOp" t " " trip(t) " " at(t) " " g
    if (t==7668 || t==7695 || t==7709) {
        u=(t==7668?7717:(t==7695?7261:7675));v=idx(u)
        if (r!=u) fail("loader jump " t)
        if (t==7668) {fn="(jxSigned ibcb ib00 ib00 ib00)";p="lhBadJump"}
        if (t==7695) {fn="(jxSigned ib0f ibf9 ibff ibff)";p="lhCall"}
        if (t==7709) {fn="(jxSigned ib72 ibff ibff ibff)";p="lhLoop"}
    }
    a=fn ? "(m (" fn " b))" : v
    operand[t]=g " " v
    if (t>7675) print "theorem lmPos" t " (q : Nat) : Eq Nat " plus("q",t-7664) " " pcOf("q",t) " := refl Nat " plus("q",t-7664) > path
    print "theorem lmExec" t " (i : SeImage) (h : LmCuts i) : LaxOp (lhCode i) " pcOf("lhQ",t) " " operand[t] " :=" > path
    if (t>7675) print "  lmPos" t " lhQ (fun (p : Nat) => LaxOp (lhCode i) p " operand[t] ") (" > path
    print "  " (fn ? "lhResolve " f " " fn " " v " " lit(ip[u]) : "lhOp " f " " v) > path
    print "    (fun (m : SpMap) (b : Nat) => refl SxSite (sxOrd " g " " a " ib70 (seBytes lmOp" t ")))" > path
    if (fn) print "    " p " (lmJump" u " i h)" > path
    if (t>7675) print "    )" > path
}
function program(    t) {
    path="HostPath.form"
    print "import HostCuts\nimport LaunchRead\nimport LaunchOp\nimport LaunchTail\nimport LaunchLookup\nimport LaunchBack\nimport LaunchSkip\nimport LaunchRaw\nimport JadeWidth" > path
    walk(7260,7264); walk(7664,7685); walk(7685,7718)
    for (t=7664;t<=7712;t++) ordinary(t)
    close(path)
}
# The recipe module is checked byte-identical by the caller. Share the
# ordinary digit constructors between the machines. Host-specific emits
# and coordinates go into HostDigits instead of shadowing guest names.
BEGIN {
    while ((rc=(getline row < "BoundDigits.form"))>0) {
        split(row,words," ")
        if (words[1]=="import") continue
        if (words[1]!="def" && words[1]!="theorem") fail("guest digit syntax")
        if (words[2] in common) fail("duplicate guest digit")
        common[words[2]]=row
    }
    close("BoundDigits.form")
    if (rc<0 || !("iDigit" in common)) fail("missing guest digits")
}
FILENAME==ARGV[1] {
    if (done) fail("extra launcher unit")
    if ($0=="BoundWhole.form") {done=1;next}
    if ($0!~/^BoundUnit(0|[1-9][0-9]*)[.]form$/) fail("invalid launcher unit")
    u=substr($0,10,length($0)-14)+0
    if (n ? u<=id[n] : u!=0) fail("unordered launcher units")
    if (n) limit[id[n]]=u
    id[++n]=u
    next
}
FILENAME==ARGV[2] {
    if (FNR==1) next
    if (FNR==2) {if ($0!="text 401000 74043 0 16926") fail("launcher layout");next}
    if (NF!=10 || $1!="site" || $2!=rows+0 || hex($3)!=4198400+len) fail("launcher row " rows)
    ip[rows+0]=hex($3); op[rows+0]=$4; field[rows+0]=$6; bytes[rows+0]=$8
    len+=length($8)/2; rows++
    next
}
FNR==1 {
    if (out) close(out)
    out=FILENAME
    sub(/^.*\//,"",out)
    if (!sub(/^Bound/,"Host",out)) fail("unexpected source")
    if (out=="HostDigits.form") print "import BoundDigits" > out
}
{
    line=renameQuote($0)
    if (out=="HostDigits.form") {
        if ($1=="import") next
        if ($1!="def" && $1!="theorem") fail("launcher digit syntax")
        split(line,words," ")
        if (words[2] in common) {
            if (line!=common[words[2]]) fail("inconsistent digit " words[2])
            next
        }
    }
    print line > out
    if (line~/^def HimPage[0-9]+ : SeImage :=/) {
        p=substr($2,7)+0
        if (p in quoted) fail("duplicate page")
        quoted[p]=line
    }
}
END {
    if (bad) exit 1
    if (!done || n!=38 || rows!=16926 || len!=74043) fail("incomplete launcher")
    limit[id[n]]=rows
    if (limit[7223]!=7685 || limit[7685]!=8139) fail("unexpected launcher split")
    ip[rows]=4198400+len
    stop=0
    while (stop in quoted) sites(stop,quoted[stop])
    if (stop!=rows) fail("missing linked launcher pages")
    slice="HostSelected.form"; types="HostSlots.form"
    print "import HostDigits" > slice
    run(7260,7264); run(7664,7685); run(7685,7718)
    close(slice)
    print "import AccessLiteral\nimport HostSelected\nimport WindowLocal" > types
    print "import SystemAssembly" > types
    for (i=1;i<=n;i++) unit(id[i])
    close(types)
    whole()
    program()
}
