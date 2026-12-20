# Project every native entry from a single disjoint partition of the
# raw prefix. Read the same windows used by installedNative. The final
# goal still refers to nLinkedSlots, not to a generated substitute.
function windows(    line,t,f,i,j,k,a,n,s) {
    while ((getline line < "Mounted.form")>0) {
        if (line!~/^def strip[0-9]+ : NLayout := /) continue
        t=split(line,f," "); k=++strips
        if (f[2]!="strip" k) reject("window index")
        layout[k]=line
        if (f[6]=="nPair") {
            childA[k]=substr(f[7],6)+0; childB[k]=substr(f[8],6)+0
            continue
        }
        if (f[6]!="nSite") reject("window")
        a=elfNum(substr(f[10],2) substr(f[9],2) substr(f[8],2)); n=0
        for (i=16;i<=t-2;i++) if (f[i]~/^b[0-9a-f][0-9a-f][)]*$/) n++
        s=site(a,n) " " f[t-1] " " f[t]
        if (a<textLo || n<=0 || a+n>headEnd || line!="def strip" k " : NLayout := nSite " s) reject("window extent")
        arguments[k]=s; firstByte[k]=a; lastByte[k]=a+n
        cut[a]=cut[a+n]=1
    }
    close("Mounted.form")
    if (!strips) reject("no windows")
}
# Native origins must be distinct from both priced assembly CALLs and
# strictly below the generated body. Use positive little-endian deltas
# as proof arguments, not host arithmetic as a separation oracle.
function wdPositive(a,b) {
    if (a>=b) reject("native origin overlaps CALL or generated text")
    return "(saBefore " substr(le32(a),1,11) " " substr(le32(b-a-1),1,11) ")"
}
function wdMap(x,y,z,    out,k,a,l,r,args,p,bodyType) {
    out="Origins.form"
    print "import NativeManifest\nimport WardSeal" > out
    print "def firstCall : XTape := " lit(x) > out
    print "def otherCall : XTape := " lit(y) > out
    print "def edgePC : XTape := " lit(z) > out
    args="firstCall otherCall edgePC"
    for (k=1;k<=strips;k++) {
        if (k in arguments) {
            a=firstByte[k]
            bodyType="WDBand " args " " lit(a)
            if (a<x) p="wdFirst " args " " lit(a) " " wdPositive(a,x)
            else if (a<y) p="wdBetween " args " " lit(a) " " wdPositive(x,a) " " wdPositive(a,y)
            else p="wdLast " args " " lit(a) " " wdPositive(y,a) " " wdPositive(a,z)
        } else {
            l=childA[k]; r=childB[k]
            bodyType="XPairP band" l " band" r
            p="wdPair band" l " band" r " limits" l " limits" r
        }
        print "def band" k " : Prop := " bodyType > out
        print "theorem limits" k " : band" k " := " p > out
    }
    print "theorem originMap : WDMap " args " nLinkedSlots := wdChart " args " nLinkedSlots " wdPositive(x,y) " " wdPositive(y,z) " limits" strips > out
    print "theorem wardedImage : WDFence " args " nLinkedSlots := wdSeal " args " nLinkedSlots originMap" > out
    close(out)
}
function rawLeaf(i,a,n,call,    t,b,id,nextPC,advance,proof) {
    t=call ? "tape" call : "slab" i
    b=lit(a); nextPC=lit(a+n); body[i]=t; rule[i]="raw" i
    print "def " t " : XTape := " tape(a,n) > dest
    low[i]=high[i]="rxNone"
    if (call) {
        if (n!=5 || index(subject[call],site(a,n) " ")!=1) reject("split call")
        high[i]="unit" call
        print "def " high[i] " : RXList := rxOne " b " " t > dest
    }
    advance="(saSlice " substr(le32(a),1,11) " " byte8(n) " " t " raCount" n ")"
    proof=(call?"rxPriceAt":"rxPartAt") " " b " " t " " nextPC " " nativeFinite(a,n) " " advance
    print "theorem " rule[i] " : RXChain " b " " t " " nextPC " " high[i] " rxNone := " proof > dest
}
function piece(i) { return i>0 ? "one" i : "both" (-i) }
function hop(i,rest) {
    return backing " " lit(pc[leftEdge[i]]) " " body[i] " " lit(pc[rightEdge[i]+1]) " " high[i] " " low[i] " " rest " " rule[i]
}
function project(k,    l,r,p) {
    if (k>0) return
    l=leftNode[k]; r=rightNode[k]
    p=hop(l,body[r]) " " piece(k)
    print "theorem " piece(l) " : RXProj " backing " " lit(pc[leftEdge[l]]) " " body[l] " := rxLeft " p > dest
    print "theorem " piece(r) " : RXProj " backing " " lit(pc[leftEdge[r]]) " " body[r] " := rxRight " p > dest
    project(l); project(r)
}
function span(lo,hi,    i,t,h,name) {
    if (!lo || hi<lo) reject("empty window")
    t=body[hi]; h=piece(hi)
    for (i=hi-1;i>=lo;i--) {
        name="joined" (++joins)
        print "theorem " name " : RXProj " backing " " lit(pc[i]) " (xJoin " body[i] " " t ") := rxBridge " hop(i,t) " " piece(i) " " h > dest
        t="(xJoin " body[i] " " t ")"; h=name
    }
    return h
}
function header(    i,j,k,a,n,call1,call2,topNode,covering,u,v,l,r,receipt) {
    headEnd=pc[3]; call1=pc[1]; call2=pc[2]
    cut[call1]=cut[call1+5]=cut[call2]=cut[call2+5]=1
    cut[textLo+12]=1
    windows()
    wdMap(call1,call2,headEnd)
    dest="Slabs.form"
    print "import InstallChain" > dest
    nodes=0; i=0
    for (a=textLo;a<headEnd;a+=n) {
        n=1
        while (n<80 && a+n<headEnd && !(a+n in cut)) n++
        i++; pc[i]=a; pos[a]=i; leftEdge[i]=rightEdge[i]=i
        rawLeaf(i,a,n,a==call1?1:(a==call2?2:0))
    }
    pc[i+1]=headEnd; pos[headEnd]=i+1
    topNode=rx(1,i)
    print "def rawText : XTape := " tape(textLo,headEnd-textLo) > dest
    backing=lit(textLo) " rawText"
    print "theorem HeadChain : RXChain " backing " " lit(headEnd) " (rxCat unit1 unit2) rxNone := " rule[topNode] > dest
    close(dest)
    dest="Slices.form"
    print "import Slabs\nimport InstallProject" > dest
    print "theorem " piece(topNode) " : RXProj " backing " " backing " := rxTop " backing > dest
    project(topNode)
    close(dest)
    dest="Backing.form"
    print "import Slices\nimport NativeManifest\nimport InstallBoot\nimport Positioned" > dest
    for (k=1;k<=strips;k++) {
        print layout[k] > dest
        if (k in arguments) {
            receipt=span(pos[firstByte[k]],pos[lastByte[k]]-1)
            covering="rxSite " backing " " arguments[k] " " receipt
        } else {
            l=childA[k]; r=childB[k]
            covering="rxPair " backing " strip" l " strip" r " native" l " native" r
        }
        print "theorem native" k " : RXSites " backing " strip" k " := " covering > dest
    }
    print "theorem nativeBacking : RXSites " backing " nLinkedSlots := native" strips > dest
    receipt=span(pos[textLo+12],pos[call1+5]-1)
    print "theorem setupBacking : RXProj " backing " pcSetup (rxPrefix elfBootCall) := " receipt > dest
    close(dest)
}
