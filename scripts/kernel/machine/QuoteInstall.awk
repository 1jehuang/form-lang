# Quote the contiguous RX segment, not a separate copy of a program.
# Each occurrence is at its actual byte PC. Adjacency (both the extent
# and the bytes themselves) is checked by RXChain. Its two difference
# lists follow the stable charged/plain partition of Gather.awk.
function reject(s) { print "segment input: " s >"/dev/stderr"; fail=1; exit 1 }
function lit(p) { return "(x8 " le32(p) " b00 b00 b00 b00)" }
function branch(lo,hi,map,op,mid) {
    if (lo>hi) return "rxNone"
    if (lo==hi) return map[lo]
    mid=int((lo+hi)/2)
    return "(" op " " branch(lo,mid,map,op) " " branch(mid+1,hi,map,op) ")"
}
function rx(lo,hi,    mid,k,l,r,params) {
    if (lo==hi) return lo
    mid=int((lo+hi)/2);l=rx(lo,mid);r=rx(mid+1,hi);k= -(++nodes)
    if (rawMode) {leftEdge[k]=lo; rightEdge[k]=hi; leftNode[k]=l; rightNode[k]=r}
    body[k]="combined" nodes
    print "def " body[k] " : XTape := xJoin " body[l] " " body[r] > dest
    high[k]=high[l]=="rxNone"?high[r]:(high[r]=="rxNone"?high[l]:"paid" nodes)
    low[k]=low[l]=="rxNone"?low[r]:(low[r]=="rxNone"?low[l]:"plain" nodes)
    if (high[k]=="paid" nodes) print "def " high[k] " : RXList := rxCat " high[l] " " high[r] > dest
    if (low[k]=="plain" nodes) print "def " low[k] " : RXList := rxCat " low[l] " " low[r] > dest
    rule[k]="glue" nodes
    params=lit(pc[lo]) " " lit(pc[mid+1]) " " lit(pc[hi+1]) " " body[l] " " body[r] " " high[l] " " low[l] " " high[r] " " low[r]
    print "theorem " rule[k] " : RXChain " lit(pc[lo]) " " body[k] " " lit(pc[hi+1]) " " high[k] " " low[k] " := rxConcat " params " " rule[l] " " rule[r] > dest
    return k
}
function leaf(i,    a,n,j,here,there,pay,proof,cell,t,fin) {
    a=pc[i]; n=pc[i+1]-a; j=row[i]; pay=charged[i]
    if (n<=0 || n>80 || index(subject[i],site(a,n) " ")!=1) reject("extent " i)
    here=lit(a);there=lit(a+n);body[i]="tape" j;rule[i]="read" j
    cell="unit" j
    print "def " body[i] " : XTape := " tape(a,n) > dest
    print "def " cell " : RXList := rxOne " here " " body[i] > dest
    high[i]=pay?cell:"rxNone";low[i]=pay?"rxNone":cell
    t=body[i]; fin=nativeFinite(a,n)
    proof="(saSlice " substr(le32(a),1,11) " " byte8(n) " " t " raCount" n ")"
    print "theorem " rule[i] " : RXChain " here " " t " " there " " high[i] " " low[i] " := " (pay?"rxPriceAt":"rxPlainAt") " " here " " t " " there " " fin " " proof > dest
}

# Stop at *either* class's next fragment boundary. Thus each physical
# cut contributes at most one consecutive run to each of two fragments.
function collect(from,to,tag,    i,b) {
    if (from>to) return "rxNone"
    b=band[from]
    if (!b || b!=band[to]) reject("straddling run")
    run[b,++width[b]]=tag
    bottom[b,width[b]]=from; top[b,width[b]]=to
    for (i=from;i<=to;i++) idTag[i]="unit" i
    return branch(from,to,idTag,"rxCat")
}
function cover(lo,hi,    n,j,k,i,d,e,p,q) {
    k=++pieces; edge[k]=lit(pc[lo]); edge[k+1]=lit(pc[hi+1])
    dest=sprintf("Sector%04d.form",k)
    print "import InstallChain" > dest
    nodes=0; p=firstPaid; q=firstFree
    for (i=lo;i<=hi;i++) {
        if (charged[i]) firstPaid++; else firstFree++
        leaf(i)
    }
    n=rx(lo,hi)
    d=collect(p,firstPaid-1,"d" k); e=collect(q,firstFree-1,"e" k)
    print "theorem Covered" k " : RXChain " edge[k] " " branch(lo,hi,body,"xJoin") " " edge[k+1] " " d " " e " := " rule[n] > dest
    close(dest)
    seg[k]="t" k; debt[k]=d=="rxNone"?d:"d" k; free[k]=e=="rxNone"?e:"e" k
    if (debt[k]!="rxNone") queues=queues debt[k] " "
    if (free[k]!="rxNone") queues=queues free[k] " "
}
function physical(    i,lo,part,j,k,bytes) {
    firstPaid=3; firstFree=firstPlain; lo=3
    for (i=3;i<=cnt;i++) {
        j=charged[i]; part=band[row[i]]
        if (i>lo && (i-lo>=96 || pc[i+1]-pc[lo]>1680 || (at[j] && at[j]!=part))) {
            cover(lo,i-1); lo=i; at[0]=at[1]=0
        }
        at[j]=part
    }
    cover(lo,cnt)
    if (firstPaid!=cost+1 || firstFree!=total+1) reject("queue length")
}
function assemble(lo,hi,    m,a,b,l,r,p) {
    if (lo==hi) return "Covered" lo
    m=int((lo+hi)/2)
    p=edge[lo] " " edge[m+1] " " edge[hi+1] " " branch(lo,m,seg,"xJoin") " " branch(m+1,hi,seg,"xJoin")
    a=branch(lo,m,debt,"rxCat") " " branch(lo,m,free,"rxCat")
    b=branch(m+1,hi,debt,"rxCat") " " branch(m+1,hi,free,"rxCat")
    return "(rxConcat " p " " a " " b " " assemble(lo,m) " " assemble(m+1,hi) ")"
}
function aggregate(    i,bind,all) {
    dest="Segment.form"
    for (i=1;i<=pieces;i++) bind=bind seg[i] " "
    paidTree=branch(1,pieces,debt,"rxCat"); freeTree=branch(1,pieces,free,"rxCat")
    print "import InstallChain" > dest
    print "theorem Assembled (" bind ": XTape) (" queues ": RXList)" > dest
    for (i=1;i<=pieces;i++)
        print "    (Covered" i " : RXChain " edge[i] " " seg[i] " " edge[i+1] " " debt[i] " " free[i] ")" > dest
    all=edge[1] " " branch(1,pieces,seg,"xJoin") " " edge[pieces+1] " " paidTree " " freeTree
    print "    : RXChain " all " := " assemble(1,pieces) > dest
    close(dest)
}

# Replay the original tree shape inside panels; at file level the
# release tree uses an ordinary midpoint (as in GatherFiles.awk).
function combine(lo,hi,file,    n,mid,l,r,g,h) {
    if (lo==hi) return file ? "Sorted" start[lo] : "(rxSingle row" lo ")"
    n=hi-lo+1
    mid=(file || n<=8 ? int((lo+hi)/2) : lo+8*int((n+7)/16)-1)
    l=combine(lo,mid,file); r=combine(mid+1,hi,file)
    g=tree[lo,mid] " " tree[mid+1,hi]
    h=cat[lo,mid] " " cat[mid+1,hi]
    tree[lo,hi]="(gTree " g ")";cat[lo,hi]="(rxCat " h ")"
    return "(rxOrderJoin " g " " h " " l " " r ")"
}

function fragment(b,    lo,hi,i,j,keys,t,layout,expanded,labels,proof) {
    lo=start[b]; hi=finish[b]
    for (i=lo;i<=hi;i++) {
        keys=keys "row" i " "
        tree[i,i]="row" i; cat[i,i]=labels[i]="(rxRow row" i ")"
    }
    for (j=1;j<=width[b];j++) {
        layout[j]=run[b,j]
        expanded[j]=branch(bottom[b,j],top[b,j],labels,"rxCat")
    }
    queue[b]=branch(1,width[b],layout,"rxCat")
    proof=combine(lo,hi,0)
    dest=sprintf("Sort%04d.form",b)
    print "import InstallOrder" > dest
    print "theorem Sorted" lo " (" keys ": GScript) : RXOrders " tree[lo,hi] " " branch(1,width[b],expanded,"rxCat") " := " proof > dest
    close(dest)
}
function arrange(    b,keys,proof,batch,input) {
    for (b=1;b<=bands;b++) fragment(b)
    dest="Sequence.form"
    for (b=1;b<=bands;b++) {
        keys=keys "part" start[b] " "
        tree[b,b]="part" start[b]; cat[b,b]=queue[b]
    }
    print "import InstallOrder" > dest
    print "theorem Organized (" keys ": GScript) (calls " queues ": RXList)" > dest
    for (b=1;b<=bands;b++)
        print "    (Sorted" start[b] " : RXOrders part" start[b] " " queue[b] ")" > dest
    proof=combine(1,bands,1)
    input="(rxCat (rxCat calls " paidTree ") " freeTree ")"
    print "    : RXOrders " tree[1,bands] " " input " := " proof > dest
    close(dest)
}
BEGIN { image("bytes","symbols",1) }
FILENAME=="budgets" { fee[$1]=1; cost++; next }
FILENAME=="sheets" {
    if ($1!=1 || $3-$2+1!=$4 || $2<=finish[bands]) reject("row partition")
    start[++bands]=$2; finish[bands]=$3
    if ($2>cost && !firstPlain) firstPlain=$2
    for (i=$2; i<=$3; i++) band[i]=bands
    next
}
{
    total++
    id=($2 in fee) ? ++paid : cost+(++plain)
    if ($4!="DReady") next
    if (!band[id]) reject("missing statement")
    row[++cnt]=id; charged[cnt]=($2 in fee)
    pc[cnt]=elfNum(substr($8,2) substr($7,2) substr($6,2))
    sub(/^theorem Bound[0-9]+ : DReady /,""); sub(/ := .*/,""); subject[cnt]=$0
}
END {
    if (fail) exit 1
    if (cnt<3 || row[1]!=1 || row[2]!=2 || !firstPlain || textLo!=1048576 || textHi>=16777216) reject("image")
    pc[cnt+1]=textHi
    collect(1,2,"calls")
    physical()
    aggregate()
    arrange()
    rawMode=1; header()
    # The protected release reuses the installation receipt at these exact
    # indices. Each consumer is checked at its own native import budget.
    args="elfBootSite elfBootCall elfBootReturn elfBootTarget edgePC endPC"
    dest="Installed.form"
    print "import InstallRelease\nimport Positioned" > dest
    print "theorem boundLabel : RXLabel := rxLabel" > dest
    print "def edgePC : XTape := " edge[1] > dest
    print "def endPC : XTape := " edge[pieces+1] > dest
    print "theorem installedImage : RXBundle " args " := rxRelease " args > dest
    close(dest)
    dest="Guarded.form"
    print "import SpanRelease\nimport Positioned" > dest
    print "def edgePC : XTape := " edge[1] > dest
    print "def endPC : XTape := " edge[pieces+1] > dest
    # Little endian low24 and the positive difference minus one. The
    # saBefore application checks the reconstructed upper limit in Form.
    floorPC=elfNum("122000")
    if (textHi>=floorPC) reject("no positive setup gap")
    print "theorem segmentBelow : SABefore endPC saFloor := saBefore " substr(le32(textHi),1,11) " " substr(le32(floorPC-textHi-1),1,11) > dest
    print "theorem guardedImage : RXBundle " args " -> SALink -> SABundle " args " := saRelease " args " segmentBelow" > dest
    close(dest)
    loads(args)
}
