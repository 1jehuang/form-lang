# Check the interfaces of the RXBundle arguments against the original
# instruction and file judgments. No proof term is synthesized here.
# Re-read the ELF independently of sector boundaries and pricing. Track
# BOTH orders of each statement: ordinal in .text and index in GScript.
function reject(s) { bad("segment " s) }
function rxPc(p) { return "(x8 " le32(p) " b00 b00 b00 b00)" }
function rxTreeOf(lo,hi,map,op,    mid) {
    if (lo>hi) return "rxNone"
    if (lo==hi) return map[lo]
    mid=int((lo+hi)/2)
    return "(" op " " rxTreeOf(lo,mid,map,op) " " rxTreeOf(mid+1,hi,map,op) ")"
}
function rxChecked(f,name,    line,hits,logfile) {
    logfile=f ".log"
    while ((getline line < logfile)>0) if (line=="checked " name " by term") hits++
    close(logfile)
    if (hits!=1) reject("unchecked " name)
}
function rxLine(f,want,proof,    line) {
    if ((getline line < f)!=1 || (proof ? index(line,want " := ")!=1 : line!=want))
        reject("index in " f)
}
function rxDone(f,name,    line) {
    if ((getline line < f)!=0) reject("trailing input in " f)
    close(f)
    rxChecked(f,name)
}
# A formal parameter of Assembled and Organized has the very same
# instantiation, expressed once as physical windows and once as rxRow
# applied to the original six fields (boundLabel in Installed).
function rxRun(lo,hi,key,    b,j) {
    if (!lo) return "rxNone"
    b=rxPart[lo]
    if (!b || rxPart[hi]!=b) reject("crossed fragment")
    j=++rxWidth[b]
    rxName[b,j]=key; rxValue[b,j]=rxTreeOf(lo,hi,rxTag,"rxCat")
    if (key!="calls") rxQueues=rxQueues key " "
    return rxTreeOf(lo,hi,rxUnit,"rxCat")
}
function rxSector(k,    f,begin,line,i,a,size,t,d,e,p,q,title,left,right,raw) {
    f=root "/" (k?sprintf("Sector%04d",k):"Slabs") ".form"
    begin=rxSeen+1
    while ((getline line < f)>0) {
        if (line~/^def rawText /) {
            if (k || raw++ || line!="def rawText : XTape := " tape(textLo,rxSplit-textLo)) reject("prefix")
            continue
        }
        if (line~/^theorem (HeadChain|Covered[0-9]+) /) break
        if (line!~/^def tape[0-9]+ /) continue
        i=rxId[++rxSeen]; a=rxAt[i]
        if (!i || (k==0)!=(rxSeen<=2)) reject("physical order")
        size=k ? (rxSeen==rxTotal?textHi:rxAt[rxId[rxSeen+1]])-a : 5
        t=tape(a,size)
        if (index(subject[i],"def row" i " : GScript := gMark " rxPc(a) " " t " ")!=1 ||
            line!="def tape" i " : XTape := " t) reject("window " i)
        rxTape[rxSeen]="tape" i; rxUnit[i]="unit" i; rxTag[i]="(rxRow row" i ")"
        rxLine(f,"def unit" i " : RXList := rxOne " rxPc(a) " tape" i)
        if (i<=cost) {
            if (d && i!=p+1) reject("priced order")
            if (!d) d=i
            p=i
        } else {
            if (e && i!=q+1) reject("ordinary order")
            if (!e) e=i
            q=i
        }
    }
    if (rxSeen<begin) reject("missing sector")
    left=rxRun(d,p,k?"d" k:"calls"); right=rxRun(e,q,"e" k)
    if (!k) {
        if (!raw || rxSeen!=2) reject("prefix calls")
        title="theorem HeadChain : RXChain " rxPc(textLo) " rawText " rxPc(rxSplit)
    } else {
        rxEdge[k]=rxPc(rxAt[rxId[begin]])
        rxD[k]=d?"d" k:"rxNone"; rxE[k]=e?"e" k:"rxNone"
        rxT[k]="t" k; rxBind=rxBind rxT[k] " "
        title="theorem Covered" k " : RXChain " rxEdge[k] " " rxTreeOf(begin,rxSeen,rxTape,"xJoin") " " rxPc(a+size)
    }
    if (index(line,title " " left " " right " := ")!=1) reject("chain " k)
    if (k) rxDone(f,"Covered" k); else close(f)
}
function rxAssembly(    f,k,all) {
    f=root "/Segment.form"
    rxLine(f,"import InstallChain")
    rxLine(f,"theorem Assembled (" rxBind ": XTape) (" rxQueues ": RXList)")
    rxEdge[rxK+1]=rxPc(textHi)
    for (k=1;k<=rxK;k++)
        rxLine(f,"    (Covered" k " : RXChain " rxEdge[k] " " rxT[k] " " rxEdge[k+1] " " rxD[k] " " rxE[k] ")")
    rxPaid=rxTreeOf(1,rxK,rxD,"rxCat"); rxFree=rxTreeOf(1,rxK,rxE,"rxCat")
    all=rxPc(rxSplit) " " rxTreeOf(1,rxK,rxT,"xJoin") " " rxPc(textHi) " " rxPaid " " rxFree
    rxLine(f,"    : RXChain " all,1)
    rxDone(f,"Assembled")
}
function rxFragment(b,    f,j,rowsIn,layout,labels,firstID) {
    firstID=part[b]
    f=sprintf("%s/Sort%04d.form",root,b)
    if (!rxWidth[b]) reject("empty run")
    for (j=1;j<=rxWidth[b];j++) {
        layout[j]=rxName[b,j]; labels[j]=rxValue[b,j]
    }
    for (j=rxBegin[b];j<rxBegin[b+1];j++) rowsIn=rowsIn "row" leaf[j] " "
    rxLine(f,"import InstallOrder")
    rxLine(f,"theorem Sorted" firstID " (" rowsIn ": GScript) : RXOrders " rxTree[b] " " rxTreeOf(1,rxWidth[b],labels,"rxCat"),1)
    rxDone(f,"Sorted" firstID)
    return rxTreeOf(1,rxWidth[b],layout,"rxCat")
}
function rxSorting(    f,b,tree) {
    f=root "/Sequence.form"
    rxLine(f,"import InstallOrder")
    rxLine(f,"theorem Organized " params " (calls " rxQueues ": RXList)")
    rxBegin[parts+1]=leaves+1
    for (b=1;b<=parts;b++) {
        tree=rxFragment(b)
        rxLine(f,"    (Sorted" part[b] " : RXOrders part" part[b] " " tree ")")
    }
    rxLine(f,"    : RXOrders " fileTree " (rxCat (rxCat calls " rxPaid ") " rxFree ")",1)
    rxDone(f,"Organized")
}
function rxBacking(    f,line,base,native,setup) {
    f=root "/Backing.form"; base=rxPc(textLo) " rawText "
    while ((getline line < f)>0) {
        if (index(line,"theorem nativeBacking : RXSites " base "nLinkedSlots := ")==1) native++
        if (index(line,"theorem setupBacking : RXProj " base "pcSetup (rxPrefix elfBootCall) := ")==1) setup++
    }
    close(f)
    if (native!=1 || setup!=1) reject("backing")
    rxChecked(f,"HeadChain"); rxChecked(f,"nativeBacking"); rxChecked(f,"setupBacking")
}
function verifyGuard(    f,args) {
    f=root "/Guarded.form"
    args="elfBootSite elfBootCall elfBootReturn elfBootTarget edgePC endPC"
    rxLine(f,"import SpanRelease")
    rxLine(f,"import Positioned")
    rxLine(f,"def edgePC : XTape := " rxPc(rxSplit))
    rxLine(f,"def endPC : XTape := " rxPc(textHi))
    rxLine(f,"theorem segmentBelow : SABefore endPC saFloor",1)
    rxLine(f,"theorem guardedImage : RXBundle " args " -> SALink -> SABundle " args,1)
    rxDone(f,"guardedImage")
    rxChecked(f,"segmentBelow")
    rxChecked(root "/BindSpanLink.form","boundSpanLink")
    rxChecked(root "/BindSpanGuards.form","boundSpanGuards")
    rxChecked(root "/BindSpanService.form","boundSpanService")
}
# Replay the three addresses against physical .text order, not the
# quotation helper's arithmetic. Form proves the interior comparisons
# and specialization to nLinkedSlots. Check both typed cuts as well.
function jointBound(family,module,type,name,jt,    f) {
    f=root "/Bind" module ".form"
    rxLine(f,"import Joint" family)
    rxLine(f,"")
    rxLine(f,"theorem bound" module " : " type " := " name)
    rxLine(f,"theorem boundJoint" family " : " jt " := jvInit" family)
    rxDone(f,"boundJoint" family)
    rxChecked(f,"bound" module)
}
function wdBound(module,type,name,    f) {
    f=root "/Bind" module ".form"
    rxLine(f,"import " module)
    rxLine(f,"")
    rxLine(f,"theorem bound" module " : " type " := " name)
    rxDone(f,"bound" module)
}
# These two files are created by the publisher, not trusted inputs.
function verifyHarbor(    f) {
    f=root "/Harbored.form"
    rxLine(f,"import Paid")
    rxLine(f,"import HarborFile")
    rxLine(f,"theorem harborImage : HBPlaced ldHead ldRO ldRW ldZ ldEnd elfBootSite elfBootCall elfBootReturn elfBootTarget endPC := hbPlaced ldHead ldRO ldRW ldZ ldEnd elfBootSite elfBootCall elfBootReturn elfBootTarget endPC paidImage")
    rxDone(f,"harborImage")
    f=root "/BindHarborDirect.form"
    rxLine(f,"import HarborDirect")
    rxLine(f,"")
    rxLine(f,"theorem boundHarborDirect (exact : HBExact) (lift : HBLift) : HBChoice HBUse := exact HBUse (hbDirect lift)")
    rxDone(f,"boundHarborDirect")
    wdBound("HarborUpgrade","HBUpgrade","hbUpgrade")
    wdBound("HarborExact","HBExact","hbExact")
    wdBound("HarborLift","HBLift","hbLift")
    wdBound("HarborSigned","HBSigned","hbSigned")
    wdBound("HarborSail","HBSail","hbSail")
    wdBound("HarborFeed","HBFeed","hbFeed")
    wdBound("HarborChart","HBChart","hbChart")
    wdBound("HarborGrant","HBDeck","hbDeck")
    wdBound("HarborLocked","(JVBundle JVStart -> JVBundle HBReady)","hbLocked")
}
function verifyOrigins(    f,line,args,n) {
    f=root "/Origins.form"
    rxLine(f,"import NativeManifest")
    rxLine(f,"import WardSeal")
    rxLine(f,"def firstCall : XTape := " rxPc(rxAt[1]))
    rxLine(f,"def otherCall : XTape := " rxPc(rxAt[2]))
    rxLine(f,"def edgePC : XTape := " rxPc(rxSplit))
    while ((getline line < f)>0 && line~/^def band[0-9]+ /) {
        n++
        if (index(line,"def band" n " : Prop := ")!=1) reject("origin order")
        rxLine(f,"theorem limits" n " : band" n,1)
    }
    args="firstCall otherCall edgePC nLinkedSlots"
    if (!n || index(line,"theorem originMap : WDMap " args " := ")!=1) reject("origin map")
    rxLine(f,"theorem wardedImage : WDFence " args " := wdSeal " args " originMap")
    rxDone(f,"wardedImage")
    rxChecked(f,"originMap")
    wdBound("WardInstall","WDInstall","wdInstall")
    wdBound("WardRelease","WDLink","wdLink")
    wdBound("VoyageServe","VOServe","voServe")
    wdBound("VoyagePromote","VOPromote","voPromote")
    wdBound("VoyageLift","(forall (scope : MRScope), MRDerive scope -> forall (permit : VOPermit) (story : VOStory), VOLaw permit story -> MRLift (voWith permit (VOKernel scope story)))","voLift")
    wdBound("VoyageLaw","(STAppend -> VOLaw PAExecute VOPersist)","voLaw")
    wdBound("VoyageApply","VOExact","voExact")
    wdBound("JointAssemble","(NRoll -> JVBoard)","jvBoard")
    wdBound("JointLink","(forall (claim : NLayout -> WDSetup -> Prop), (JVBundle JVStart -> JVBundle claim) -> JVCase claim)","jvLink")
    jointBound("Mode","UprightBankMode","URInitMode","urInitMode","JVInitMode")
    jointBound("Output","UprightBankOutput","URInitOutput","urInitOutput","JVInitOutput")
    jointBound("Random","UprightBankRandom","URInitRandom","urInitRandom","JVInitRandom")
    jointBound("Registers","ShelfRegisters","NInitRegisters","nInitRegisters","(URInitRegisters -> JVInitRegisters)")
    jointBound("Strings","UprightBankStrings","URInitStrings","urInitStrings","JVInitStrings")
    jointBound("Validation","UprightBankValidation","URInitValidation","urInitValidation","JVInitValidation")
}
function verifyInstall(    f) {
    image(root "/bytes",root "/symbols",1)
    if (files!=1 || rxTotal!=leaves || rxTotal<3 || rxId[1]!=1 || rxId[2]!=2 || textLo!=1048576) reject("extent")
    rxSplit=rxAt[rxId[3]]
    rxSector(0)
    while (rxSeen<rxTotal) rxSector(++rxK)
    rxBacking()
    rxAssembly()
    rxSorting()
    verifyOrigins()
    verifyHarbor()
    f=root "/Installed.form"
    rxLine(f,"import InstallRelease")
    rxLine(f,"import Positioned")
    rxLine(f,"theorem boundLabel : RXLabel := rxLabel")
    rxLine(f,"def edgePC : XTape := " rxPc(rxSplit))
    rxLine(f,"def endPC : XTape := " rxPc(textHi))
    rxLine(f,"theorem installedImage : RXBundle elfBootSite elfBootCall elfBootReturn elfBootTarget edgePC endPC",1)
    rxDone(f,"installedImage")
    rxChecked(f,"boundLabel")
    verifyGuard()
    verifyLoad()
    print "Form: checked placement of " textHi-textLo " executable bytes in " rxK+1 " contiguous fragments"
}
