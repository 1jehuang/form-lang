# LC_ALL=C. Inputs: ordered unit and page lists, authenticated model and
# the GuardLink inventory. Nothing printed here is an axiom. Each unit is
# checked with the actual imPage bodies and then applied by exact name.
function fail(s) { bad=1; print "kernel caller: " s > "/dev/stderr"; exit 1 }
function nat(x) { return x~/^(0|[1-9][0-9]*)$/ && x+0<=2147483647 }
function hex(s,   i,t) {
    if (s!~/^[a-f0-9]+$/ || length(s)>8) fail("bad hex field")
    t=0
    for (i=1;i<=length(s);i++) t=t*16+index("0123456789abcdef",substr(s,i,1))-1
    return t
}
function digit(x,   v) {
    if (!x) return "nz"
    if (x<16) return "(n" x%2 " " digit(int(x/2)) ")"
    return "(jjHex" sprintf("%x",x%16) " " digit(int(x/16)) ")"
}
# A measured coordinate often shares all but its last three hex digits
# with other sites. Define the high part once as an ordinary N. The
# existing jjHex constructors then supply exactly the low twelve bits.
function coordinate(x,   hi,k,s) {
    if (x<4096) return digit(x)
    hi=int(x/4096)
    if (!(hi in heads)) {
        heads[hi]="jmHi" hi
        print "def " heads[hi] " : N := " digit(hi) > digits
    }
    s=heads[hi]
    for (k=256;k>=1;k=int(k/16))
        s="(jjHex" sprintf("%x",int(x/k)%16) " " s ")"
    return s
}
function num(x,   s) {
    if (x<0 || x>2147483647 || x!=int(x)) fail("bad coordinate " x)
    if (!(x in defined)) {
        s=coordinate(x)
        print "def jmN" x " : N := " s > digits
        defined[x]=1
    }
    return "jmN" x
}
function val(x) { return "(val " num(x) ")" }
function lit(x) { return x<256 ? sprintf("ib%02x",x) : val(x) }
function bit(p) { return p?"yes":"no" }
function base(x) { return val(x) " " val(ip[x]) }
function orig(p) { return num(p) " " num(ip[p]) }
function refl(x) { return "(refl Nat " x ")" }
function rel(o) { return o~/^[CIJH]$/ }
# Split only pages needed by a demand. Re-use the exact site expressions
# in the measured page, and prove the split and its lengths in Form.
function parse(p,   line,f,s,t,x,n,j,k) {
    if (p in parsed) return
    parsed[p]=1;f="BoundPage" owner[p] ".form"
    while ((getline line < f)>0 && index(line,"def imPage" p " : SeImage := ")!=1) {}
    close(f)
    sub(/^def imPage[0-9]+ : SeImage := /,"",line)
    n=split(line,t,/sePush /)
    if (n!=after[p]-p+1 || t[1]!="") fail("different fragment width " p)
    for (x=p;x<after[p];x++) {
        s=t[2+x-p]
        if (x+1==after[p]) {
            if (!sub(/ \(seEnd\)+$/,"",s)) fail("page tail " p)
        } else if (!sub(/ \($/,"",s)) fail("page element " x)
        elem[x]=s
    }
}
function piece(l,r,  s,u) {
    s="seEnd"
    for (u=r-1;u>=l;u--) s="(sePush " elem[u] " " s ")"
    return s
}
function cut(x,   p,w,a,b,t,u,j,d,q) {
    if (x in term) return term[x]
    p=page[x];parse(p);w="imPage" p;a=ip[x];b=ip[x+1];j=x-p;d=a-ip[p]
    print "def jmOp" x " : SeSite := " elem[x] > cert
    print "def jmPre" x " : SeImage := " piece(p,x) > cert
    print "def jmRest" x " : SeImage := " piece(x+1,after[p]) > cert
    print "theorem jmLoc" x " : JxLoc jmPre" x " " base(p) " " base(x) " :=" > cert
    print "  jxPage jmPre" x " " orig(p) " " orig(x) " " num(j) " " num(d) " " refl(lit(j)) " " refl(lit(d)) " decide decide" > cert
    t="jmOp" x " jmRest" x " " base(x) " " val(b)
    print "theorem jmCut" x " (i : SeImage) (h : PhWindow i " w " " base(p) ") : JyLoc i " t " :=" > cert
    print "  jySlice i " w " jmPre" x " jmOp" x " jmRest" x " " base(p) " " base(x) " " val(b) " h (refl SeImage " w ") jmLoc" x > cert
    print "    (jyWidth jmOp" x " " num(a) " " num(b-a) " " num(b) " " refl(lit(b-a)) " decide)" > cert
    term[x]="i " t " (jmCut" x " i h)"
    return term[x]
}
function placed(x,v) {
    return "(fun (m : SpMap) (b : Nat) => refl SxSite (sxOrd so_" op[x] " " v " " lit(frame[x]) " (seBytes jmOp" x ")))"
}
# The opcodes and immediates below are demands on siCode, never data
# supplied to a replacement interpreter. A relative operand is the result
# of looking up the computed target address in the entire linked image.
function u32(z,neg,codeByte,   i,s,e,h,a,b) {
    s="(zzByte " num(z);h=""
    for (i=length(codeByte)-7;i<=length(codeByte);i+=2) {
        a=substr(codeByte,i,2);b="ib" a
        if (neg) b="(encFlip " b ")"
        s=s " " b
        h=h " " refl(lit(neg?255-hex(a):hex(a)))
    }
    return s h " (refl N nz))"
}
function at(x,t,  p,j,u,v,k,f,g,s,a,b,d,long,bits,i,z,proof,r) {
    p=page[x];j=x-t;k=lit(frame[x]);u=cut(x) " so_" op[x]
    if (!rel(op[x])) {
        v=lit(arg[x]);proof="(jyAt " u " " v " " k " " placed(x,v) ")"
    } else {
        a=ip[x+1];b=ip[arg[x]];d=a>b?a-b:b-a
        s=code[x];long=length(s)>4
        if (length(s)!=4 && length(s)!=10 && length(s)!=12) fail("relative width " x)
        bits=""
        for (i=length(s)-(long?7:1);i<=length(s);i+=2) bits=bits " ib" substr(s,i,2)
        f="(" (long?"jxSigned":"jxBrief") bits ")"
        g=(a>b?(long?"jxBack":"jxMinus"):(long?"jxLong":"jxShort")) " " num(a) " " num(b) " " num(d)
        if (long && a>b) g=g " " num(d-1)
        g=g bits (a>b?" decide ":" (refl Bit no) ") (long?u32(a>b?d-1:d,a>b,s):refl(val(d))) (long && a>b?" decide":"") " decide (refl N nz)"
        v="(seLookup gePC i " val(b) ")"
        proof="(jyVia " u " " k " " f " " val(b) " " placed(x,"(m (" f " b))") " (" g "))"
        if (op[x]=="C" && arg[x]==home) {
            proof="(jxHomeCall i " val(x) " " k " home " proof ")"
            v="wcPc"
        }
    }
    z="jmSite" x
    print "theorem " z " (i : SeImage) (home : PhJump i wcPc jxHome) (h : PhWindow i imPage" p " " base(p) ") :" > cert
    print "    JrAt (seLink gePC i) (add " val(t) " " lit(j) ") so_" op[x] " " v " " k " :=" > cert
    print "  jyStep (seLink gePC i) " num(t) " " num(x) " " lit(j) " " num(j) " " refl(lit(j)) " decide so_" op[x] " " v " " k > cert
    print "    " proof > cert
    return "(" z " i home " window[p] ")"
}
function landing(t,   x,p,a,b,c) {
    x=t-1;p=page[x];a=ip[x];b=ip[t];c=cut(x)
    print "theorem jmHere" t " (i : SeImage) (h : PhWindow i imPage" p " " base(p) ") : JxAll i jmMark" t " :=" > cert
    print "  jyLand " c " " val(t) " (jxStep " num(x) " " num(t) " decide) (jxPositive " num(a) " " num(b) " " num(b-a-1) " decide)" > cert
    return "(jmHere" t " i " window[p] ")"
}
function add(key,kind,args,proof) {
    terms[++nl]="(jx" kind " " args ")"
    leaf[nl]="jm" kind key
    attributes[leaf[nl]]=args
    print "def " leaf[nl] " : JxBook := jx" kind " " args > mapfile
    binds=binds "  let h" nl " := " proof ";\n"
}
function item(x,  u,y,b,f,j,n,s) {
    n=width[x]
    if (n==5) {
        u=val(x) " " bit(op[x+1]=="V") " " bit(op[x+2]=="Y") " " lit(arg[x]) " " lit(arg[x+1]) " " lit(arg[x+2]) " " lit(arg[x+4]) " " lit(frame[x])
        f="jxAskAll i " u " (jxZone " num(x) " jjPc" (x+3) " decide jjCheck" (x+3) ")"
        b="Ask"
    } else if (n==4) {
        u=val(x) " " bit(op[x+3]=="I") " " bit(arg[x+1]) " " lit(arg[x]) " " lit(frame[x]) " " val(ip[arg[x+3]])
        f="jxCheck i " u
        b="If"
    } else {
        s=rel(op[x]); y=s?val(ip[arg[x]]):lit(arg[x])
        u=val(x) " so_" op[x] " " bit(s) " " y " " lit(frame[x])
        f="jxRest i " u
        b="Extra"
    }
    for (j=0;j<n;j++) f=f "\n    " at(x+j,x)
    add(x,b,u,"(" f ")")
}
function pairs(l,r,   k,a,b,h,d) {
    if (r<l) { proof[0]="(jxEmpty i)"; return "jxNil" }
    if (l==r) { proof[l]="h" l;return leaf[l] }
    k=int((l+r)/2);a=pairs(l,k);b=pairs(k+1,r)
    h="(jxPair i " a " " b " " proof[l] " " proof[k+1] ")"
    proof[l]=h
    terms[l]="(jxBoth " terms[l] " " terms[k+1] ")"
    d="jmSub" unit "a" l "b" r
    lhs[d]=a;rhs[d]=b
    print "def " d " : JxBook := jxBoth " a " " b > mapfile
    return d
}
# imImage is the measured left fold of the pages of this unit. Prove
# lengths once and reuse them for slicing (including a cross-page site).
function image(p) { return (p==unit?"imPage":"imImage") p }
function emit(l,r,   z,p,q,d,e,last,s,x,h,j,b,f) {
    unit=l;nl=0
    mapfile="JadeMap" l ".form";cert="JadeProof" l ".form"
    print "import JadeDigits\nimport JadeTree" > mapfile
    print "import JadeMap" l "\nimport BoundUnit" l "\nimport JadeLocal" > cert
    for (p=l;p<r;p=q) {
        q=after[p];d=q-p;e=ip[q]-ip[p]
        if (d<1 || d>255 || e<1 || e>255 || q>r) fail("bad page " p)
        print "theorem jmPage" p " : JxLoc imPage" p " " base(p) " " base(q) " :=" > cert
        print "  jxPage imPage" p " " orig(p) " " orig(q) " " num(d) " " num(e) " " refl(lit(d)) " " refl(lit(e)) " decide decide" > cert
        if (p!=l) {
            print "theorem jmSize" p " : JxLoc " image(p) " " base(l) " " base(q) " :=" > cert
            print "  jxPlus " image(last) " imPage" p " " base(l) " " base(p) " " base(q) " " span[last] " jmPage" p > cert
        }
        span[p]=(p==l?"jmPage":"jmSize") p
        window[p]=(p==l?"cutP":"pg") p
        last=p
    }
    binds=""
    for (x=l;x<r;x++) {
        if (x in width) item(x)
        if (x+1 in target) add(x+1,"Mark",base(x+1),landing(x+1))
    }
    b=pairs(1,nl);subbook["jmBook" l]=b
    # Keep local proof names out of the public dependent telescope.
    # Expand the same balanced tree of demands directly; local lemmas
    # still use their shorter names, so the checker confirms conversion.
    print "def jmBook" l " : JxBook := " (nl?terms[1]:b) > mapfile
    print "def JxSlot" l " (s : Slab) : Prop := JxSlot s " base(l) " " base(r) " jmBook" l > mapfile
    print "theorem jmUnit" l " : JxSlot" l " imBlock" l " :=" > cert
    print "  jxLocal " image(last) " " base(l) " " base(r) " jmBook" l " " span[last] > cert
    print "  (fun (i : SeImage) (cutP" last " : PhWindow i " image(last) " " base(l) ") (home : PhJump i wcPc jxHome) =>" > cert
    if (nl) for (p=last;p>=l;p=q) {
        q=prevPage[p]
        if (p>left[l]) print "  let cutP" q " := jxLeft i " image(q) " imPage" p " " base(l) " cutP" p ";" > cert
        if (sites[p] || jumps[p]) {
            s="cutP" p
            if (p!=l) {
                print "  let pg" p " := jxRight i " image(q) " imPage" p " " base(l) " " base(p) " " span[q] " cutP" p ";" > cert
                s="pg" p
            }
        }
        if (p==left[l]) break
    }
    print binds "  " proof[nl?1:0] ")" > cert
    close(cert); close(mapfile)
}
function combine(l,r,   j,a,b,t,tag) {
    if (l==r) {
        parts[l]=subtree[l]="u" id[l];out[l]="h" id[l]
        return "jmBook" id[l]
    }
    j=int((l+r)/2);a=combine(l,j);b=combine(j+1,r)
    tag="v" id[l] "u" id[r]
    t="jmF" tag;lhs[t]=a;rhs[t]=b
    print "def " t " : JxBook := jxBoth " a " " b > setfile
    subtree[l]="(slabPair " subtree[l] " " subtree[j+1] ")"
    out[l]="(jxJoin " parts[l] " " parts[j+1] " " base(id[l]) " " base(id[j+1]) " " base(id[r+1]) " " a " " b " " out[l] " " out[j+1] ")"
    if (r-l+1<nu) tmp=tmp "  let " tag " := slabPair " parts[l] " " parts[j+1] ";\n"
    parts[l]=tag
    return t
}
function whole(   u,j,z,root) {
    setfile="JadeSet.form";apply="ApplyJade.form"
    z=""
    for (j=1;j<=nu;j++) {
        u=id[j]
        print "import JadeMap" u > setfile
        z=z " (h" u " : JxSlot" u " u" u ")\n"
    }
    root=combine(1,nu);topbook=root
    print "def jmAll : JxBook := " root > setfile
    print "def JxViews (s : Slab) : Prop := JxSlot s zero gePC " base(ns) " jmAll" > setfile
    print "theorem jmReady (s : Slab) (h : JxViews s) (jump : PhJump (slabImage s) wcPc jxHome) : JxAll (slabImage s) jmAll :=" > setfile
    print "  jxOpen (slabImage s) " base(ns) " jmAll h jump" > setfile
    close(setfile)
    print "import JadeJoin\nimport JadeSet" > apply
    printf "theorem admittedJade (" > apply
    for (j=1;j<=nu;j++) printf "u%s ",id[j] > apply
    print ": Slab)" > apply
    print z " : JxViews " subtree[1] " :=" > apply
    print tmp "  " out[1] > apply
    close(apply)
}
FILENAME==ARGV[1] {
    if (NF!=1 || $1!~/^BoundPage[0-9]+\.form$/) fail("malformed unit")
    u=substr($1,10,length($1)-14)
    if (!nat(u) || (nu?u+0<=id[nu]:u!=0)) fail("unit order")
    id[++nu]=u+0;unitAt[u]=1
    next
}
FILENAME==ARGV[2] && $1~/^imPage/ {
    p=substr($1,7)
    if (NF!=1 || !nat(p) || (np?p+0<=last:p!=0)) fail("page order")
    if (np) { prevPage[p]=last;after[last]=p+0 }
    np++; last=p+0;beginAt[last]=1
    next
}
FILENAME==ARGV[3] && $1=="site" {
    if (NF!=10 || !nat($2) || $2!=ns++ || $8!~/^[0-9a-f]+$/ || length($8)%2) fail("site order")
    if ($2 in beginAt) p=$2+0
    if ($2 in unitAt) u=$2+0
    if ($9=="userOk" && !found) { home=$2+0;found=1 }
    if ($4=="C") calls[$2]=hex($6)
    page[$2]=p; owner[$2]=u
    ip[$2]=hex($3);code[$2]=$8;model[$2]=$4 " " $5 " " $6 " " $7 " " $9 " " $10
    if ($2 && ip[$2]!=end) fail("noncontiguous model")
    end=ip[$2]+length($8)/2
    next
}
FILENAME==ARGV[4] {
    x=$1+0
    if (NF!=7 || !nat($1) || !nat($6) || !nat($7) || (nr && x<=row[nr])) fail("inventory order")
    if (model[x]!=($4 " " $5 " " sprintf("%x",$6) " " $7 " " $2 " " $3)) fail("different site " x)
    row[++nr]=x;op[x]=$4;arg[x]=$6+0;frame[x]=$7+0;sites[page[x]]=1
    if (rel($4)) {
        if (!arg[x] || arg[x]>=ns) fail("bad target")
        target[arg[x]]=1;jumps[page[arg[x]-1]]=1
    }
}
END {
    if (bad) exit 1
    if (!found || !ns || !nr || !np || nu!=270 || last>=ns || !nat(probes) || !probes) fail("incomplete inventory")
    ip[ns]=end;after[last]=ns;id[nu+1]=ns
    for (j=1;j<=nr;j+=n) {
        x=row[j];n=1
        if (op[x]=="S" && op[x+3]=="C" && arg[x+3]==home) {
            if (op[x+1]!~/^[VW]$/ || op[x+2]!~/^[YZ]$/ || op[x+4]!="m") fail("bad call " x)
            n=5;delete calls[x+3];count++
        } else if (op[x]=="k" && op[x+1]=="c" && op[x+2]=="D" && op[x+3]~/^[IJ]$/) n=4
        for (i=0;i<n;i++) if (row[j+i]!=x+i || owner[x+i]!=owner[x] || frame[x+i]!=frame[x]) fail("unmatched run " x)
        width[x]=n
    }
    for (x in calls) if (calls[x]==home) fail("missing guard " x)
    if (count!=probes) fail("different call count")
    for (x=0;x<ns;x++) if (!(owner[x] in left) && (sites[page[x]] || jumps[page[x]])) left[owner[x]]=page[x]
    digits="JadeDigits.form"
    print "import JettyDirect" > digits
    for (j=1;j<=nu;j++) emit(id[j],id[j+1])
    whole();route();close(digits)
}

# Index the same typed tree in both directions. A generated path is a
# Form projection, not a row accepted by matching the ordinal in awk.
# Reaching a comparison in a different unit or through a relative jump
# still requires both the actual code and the corresponding landing.
function down(b,h,    o,l,r,a) {
    if (b=="jxNil" || (b in subbook && subbook[b]=="jxNil")) return
    if (b in expose) fail("duplicate catalogue node " b)
    expose[b]="jvn" ++paths
    print "theorem " expose[b] " : JvHas jmAll " b " := " h > walk
    o=(b in subbook?subbook[b]:b)
    if (o!=b) expose[o]=expose[b]
    if (o in lhs) {
        l=lhs[o]; r=rhs[o]; a=" jmAll " l " " r " " expose[b]
        down(l,"jvLeft" a); down(r,"jvRight" a)
    }
}
function take(b) {
    if (!(b in expose)) fail("missing path " b)
    return expose[b]
}
function plus(p,x,   tag) {
    tag=x==p+5?"jvNext":x==p+6?"jvSix":x==p+7?"jvMore":""
    if (!tag) fail("wrong caller distance " p)
    return "(" tag " " num(p) " " num(x) " decide)"
}
function pos(p,x,    s) {
    s="(succ (jrNext " val(p) "))"
    if (x>=p+6) s="(succ " s ")"
    if (x>=p+7) s="(succ " s ")"
    return s
}
function step(p,x,   y,k,b,e) {
    y=arg[x];k=lit(frame[x]);b=take("jmExtra" x)
    e=" jmAll " pos(p,x) " " val(x) " so_" op[x] " " lit(y) " " k
    if (rel(op[x])) return "(jvRel" e " " val(ip[y]) " " plus(p,x) " " b " " take("jmMark" y) ")"
    return "(jvLit" e " " plus(p,x) " " b ")"
}
function use(p,   pc,q,z,to,a,k,f,h,v,r,g,b,s,t,op1,u,j,d) {
    pc=p+5;k=lit(frame[p]);s=lit(arg[p+4]);h=take("jmAsk" p)
    u=attributes["jmAsk" p]
    r="jvAsk jmAll " u " " h " "
    a=" jmAll " pos(p,pc) " " s " " k
    op1=op[pc]
    if (op1=="k" && op[pc+1]=="O" && op[pc+2]=="y") {
        forwards++
        return "(" r "(jvReturn" a " " step(p,pc) " " step(p,pc+1) " " step(p,pc+2) "))"
    }
    q=op1=="H"?arg[pc]:op1=="k"?pc:pc+2
    if (width[q]!=4 || arg[q]!=arg[p+4] || frame[q]!=frame[p]) fail("wrong result slot " p)
    z=arg[q+3];d=bit(op[q+3]=="I") " " bit(arg[q+1]) " " val(z) " " val(ip[z])
    b=take("jmIf" q) " " take("jmMark" z)
    if (q==pc) {
        straight++
        sub(/^\(val jmN[0-9]+\)/,num(p),u)
        return "(jvFast jmAll " u " " num(q) " " d " " h " " b " decide)"
    }
    v=val(q) " " s " " k " " d
    g="(jvGuard jmAll " v " " b ")"
    if (op1=="H") {
        skips++
        return "(" r "(jvOver" a " " base(q) " " d " " step(p,pc) " " take("jmMark" q) " " g "))"
    }
    g="(jvAt jmAll " pos(p,q) " " v " " plus(p,q) " " g ")"
    to=arg[pc+1];j=step(p,pc) " " step(p,pc+1)
    if (op1=="l" && op[pc+1]=="m") {
        saves++
        return "(" r "(jvWrite" a " " lit(arg[pc]) " " lit(to) " " d " " j " juAway " g "))"
    }
    if (op1=="S" && op[pc+1]=="C") {
        switches++
        return "(" r "(jvSwitch" a " " lit(arg[pc]) " " base(to) " " d " " j " (refl Nat jqPc) " take("jmMark" to) " " g "))"
    }
    fail("unknown guard continuation " p)
}
function up(b,   o,l,r,h,y) {
    o=(b in subbook?subbook[b]:b)
    if (o=="jxNil") return "(jvNil jmAll)"
    if (o in lhs) {
        l=lhs[o];r=rhs[o]
        h="(jvPair jmAll " l " " r " " up(l) " " up(r) ")"
    } else if (o~/^jmAsk/) h=use(substr(o,6)+0)
    else {
        y=(o~/^jmIf/?"jvIf":o~/^jmMark/?"jvMark":"jvOther")
        h="(" y " jmAll " attributes[o] " " take(o) ")"
    }
    if (b in subbook || b~/^jmF/) {
        y="jvp" ++ups
        print "theorem " y " : JvRoute jmAll " b " := " h > walk
        return y
    }
    return h
}
function route(   r) {
    walk="JavelinSet.form"
    print "import JadeSet\nimport JavelinFast" > walk
    down(topbook,"jvId jmAll")
    r=up(topbook)
    if (forwards!=1 || skips!=1 || switches!=1 || saves!=1 || straight+4!=probes) fail("incomplete consumer coverage")
    print "theorem jvCovered : JvRoute jmAll jmAll := " r > walk
    close(walk)
}
