# Stack prices are guesses in words, not an authorization oracle. Each
# node has one definition in Rates.form. The proof checker recomputes
# the caller and callee prices for every encoded direct CALL.
function zFlag(a,b) {
    if (a=="spWalk" && b==a) return "Walk"
    if (a=="elfObject" && b==a) return "Elf"
    if (a=="eventReady" && b=="evScan") return "Event"
    return "Keep"
}
function zPrice(    j,f,u,name,base,a,b,i,newcost,slack,t) {
    # Guess prices; only the inequalities from their application matter.
    for (name in signature) {
        zFee[name]=(name=="kIdle" ? 25 : name=="getEntropy" ? 2 : 1)
        zNeed[name]=0
    }
    for (j=1;j<=rows;j++) {
        zLast[procName[j]]=limit[j]
        if (statement[j]!~/^(enter|call) /) continue
        split(statement[j],f," "); a=procName[j]
        if (f[1]=="enter") {
            if (f[2]!=a || entry[a]!=address[j]) reject("missing entry")
            zAt[a]=j; zFrame[a]=2*int((extent[j]+1)/2)+2
        } else {
            b=f[2]; t=++zLinks; zAtCall[t]=j; zIndex[j]=t; zOwner[t]=a; zCallee[t]=b
            zRec[t]=zFlag(a,b); zExtra[t]=(zRec[t]=="Keep" ? 0 : 42)
        }
    }
    for (i=0;i<=procedures;i++) {
        u=0
        for (a in zFrame) zFee[a]=zFrame[a]+zNeed[a]
        for (t=1;t<=zLinks;t++) {
            a=zOwner[t]; b=zCallee[t]; newcost=zFee[b]-zExtra[t]
            if (newcost>zNeed[a]) {zNeed[a]=newcost; u=1}
        }
        if (!u) break
    }
    if (u) reject("unbounded calls")
}

function zB(n) {
    if (n<0 || n>255 || n!=int(n)) reject("invalid stack operand")
    return sprintf("b%02x",n)
}
function zLow3(n) {
    if (n<0 || n>=16777216 || n!=int(n)) reject("stack PC out of range")
    return substr(le32(n),1,11)
}
function zLiteral(n) { return "(zLow " zLow3(n) ")" }
function zName(a) {
    if (!(a in entry)) reject("missing stack node")
    return "zP" entry[a]
}
function zCount(i) {
    if (i<0 || i>225 || i!=int(i)) reject("stack count out of bounds")
    return "zW" i
}
function zRate(s) {
    if (s!~/^[ A-Za-z0-9_():=]+$/ || length(s)>1024) reject("invalid price row")
    print s > rates
}
function zTable(    i,a,p,j,f,d,cap,rawCount,labels,n,x,id) {
    if (!rates || !budgets) reject("missing stack table outputs")
    zPrice()
    zRate("import StackGrade"); zRate("import GatePC"); zRate("import LiveView")
    zRate("def zW0 : XCount := xNone"); zRate("theorem zF0 : ZNum zW0 := zEmpty")
    for (i=1;i<=225;i++) {
        x=int(i/2); j=i-x
        zRate("def zW" i " : XCount := " (i==1?"zOne":"zPlus zW" x " zW" j))
        zRate("theorem zF" i " : ZNum zW" i " := " (i==1?"zNOne":"zSum zW" x " zW" j " zF" x " zF" j))
    }
    for (i=1;i<=rows;i++) if (zAt[procName[i]]==i) {
        a=procName[i]; p=zName(a); id=entry[a]; f=zFrame[a]-2; d=zNeed[a]
        x=zLiteral(id) " " zLiteral(zLast[a]) " " zCount(f) " " zCount(d) " xArg" signature[a]
        zRate("def " p " : ZNode := zCode " x)
        zRate("theorem zG" id " : ZGenerated " p " := zGenerated " x " zF" f " zF" d)
        zRate("theorem zR" id " : ZRoom (zFee " p ") := zRoom " p " zG" id)
    }
    # Only closed names from this fixed service list enter the proof.
    n=split("kIdle readFault getEntropy burstBytes kInvalidate kLoadFP kGetFS putByte kSetGS kClock kZero kFlush kPrefix kCopy kFill wallRead kEnter kSaveFP kHalt debugBytes kSetWords kSwitch kSetFS kGetGS kVacant kRoot",labels," ")
    for (i=1;i<=n;i++) {
        a=labels[i]; if (!(a in signature) || (a in zAt)) continue
        p=zName(a); id=entry[a]; cap=(a=="kIdle" ? "zIdleCost" : a=="getEntropy" ? "zTwo" : "zOne")
        zRate("def " p " : ZNode := zPort " zLiteral(id) " " zCount(zFee[a]) " xArg" signature[a])
        j=zFee[a]-1
        zRate("theorem zR" id " : ZRoom (zFee " p ") := zDevice zW" j " zF" j)
        zRate("theorem zN" id " : ZNeed " p " pc" labels[i] " " cap " := zNeed " p " " cap " (zSame " cap ")")
        zCovered[a]=1
    }
    for (a in signature) if (!(a in zAt) && !(a in zCovered)) reject("unpriced service")
    if (close(rates)!=0) reject("writing stack prices")
}

# Each signed sum below is recomputed on bytes in Form. The emitter
# also quotes the expected result separately, including its high byte.
function zRel(a,b,    v,s) {
    v=zLow3(a); s=le32(b-a)
    return "(zRel " v " " s " " zLow3(b) " (oPlus32 " v " b00 " s "))"
}
function zContain(a,b) {
    return "(zAhead " zLiteral(a) " " zLiteral(b) " " zLow3(b-a) " " zRel(a,b) ")"
}
function zPast(a,n,    b) {
    b=tape(a,n-a)
    return "(zNext " zLiteral(a) " " b " " zLiteral(n) " " zB(n-a) " (zExact (zSize " b ")) " zRel(a,n) ")"
}
function zPadCost(a,n) {
    if (n<0 || n>225) reject("price inequality")
    return "(zSlack (zFee " zName(a) ") " zCount(n) " zF" n ")"
}
function zBudget(kind,fields,x) {
    x=kind " " fields " := z" substr(kind,2) " " fields " " x
    if (length(x)>24000 || x!~/^[ A-Za-z0-9_():=]+$/ || bound<=zPrevious) reject("invalid stack receipt")
    # No raw strings or identifiers from the candidate reach the checker.
    # Bound0 is replaced by the exact (renumbered) theorem just above it.
    print "Bound" bound,x > budgets
    zPrevious=bound; zQuoted++
}
function zRootAt(at,name,    n,key,x,d) {
    n=at+5; key=zName(name); d="(xS32 " le32(entry[name]-n) ")"
    x=d " Bound0 " zPast(at,n) " " zRel(n,entry[name])
    x=x " (zCeiling " key " zR" entry[name] " " zPadCost(name,225-zFee[name]) ")"
    zBudget("ZHandoff",key " " site(at,5) " " zLiteral(n),x)
}
function zPrologue(kind,input,used,guard,    p,d,n,j,caseTag,x,slots,argc) {
    p=zName(owner); n=8*(zFrame[owner]-2)
    d=n?signedWord(n,shortDisp(n)):"xZero"
    caseTag=n?"(ZEnter_arity" substr(kind,6) " " d ")":"ZEnter_bare"
    x=d " zG" entry[owner] " Bound0 " caseTag
    x=x " (zBytes (zSlots " p ") " zB(n%256) " " zB(int(n/256)) " (zExact (zTimes (zSlots " p ") zEight)))"
    argc=substr(kind,6)+0; slots="(zSlots " p ")"
    if (argc) {
        j=n/8-argc
        x=x " (zArgs" argc " " slots " (zSlack " zCount(argc) " " zCount(j) " zF" j "))"
    } else x=x " (zNoArgs " slots ")"
    zBudget("ZEntry",p " " tape(start,pc-start) " " input " " used " " guard,x " (zApplies " p ")")
}
function zLinked(kind,obs,used,    a,b,t,m,i,s,d,v,localPC,rate,fields,x) {
    t=zIndex[zRow]; a=owner; b=zCallee[t]; m=zRec[t]
    if (!t || zOwner[t]!=a) reject("call profile")
    d="(xS32 " le32(entry[b]-pc) ")"
    if (m=="Walk") s="ZCall_walk " d " " zArg[1] " " zArg[2] " " zArg[4] " " zArg[5]
    else if (m=="Elf") s="ZCall_elf " d " " zArg[1] " " zArg[2]
    else if (m=="Event") s="ZCall_event " d " " zArg[1]
    else {
        s="ZCall_arity" substr(kind,5) " " d
        for (i=1;i<=substr(kind,5)+0;i++) s=s " " zArg[i]
    }
    v=zName(a) " " zName(b) " z" m
    rate="(zEdge " v (m=="Keep"?" xNone zKeepClass zEmpty":" zCharge z" m "Class zNCharge")
    rate=rate " zR" entry[b] " " zPadCost(b,zNeed[a]+zExtra[t]-zFee[b]) ")"
    fields=v " " site(start,pc-start) " " zLiteral(pc) " " obs " " used
    x=d " zG" entry[a] " Bound0 (" s ") " zContain(entry[a],start) " " zContain(pc,zLast[a])
    x=x " " zPast(start,pc) " " zRel(pc,entry[b]) " " rate
    zBudget("ZVisit",fields,x " xFeeds" substr(obs,2))
}
function zSeal() {
    if (zQuoted!=procedures+zLinks+2 || close(budgets)!=0) reject("incomplete stack prices")
}
