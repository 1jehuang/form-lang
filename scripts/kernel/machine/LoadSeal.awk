# Consume only the canonical, finite byte-tree language, in file order.
# The parser deliberately does not know how QuoteLoads splits subtrees.
function ldTree(depth,    n,i,s) {
    if (depth>32 || ldPos>ldN) reject("load tree")
    s=ldToken[ldPos++]
    if (s=="(xJoin") { ldTree(depth+1); ldTree(depth+1) }
    else {
        if (s!~/^[(]x([1-9]|10)$/) reject("load constructor")
        n=substr(s,3)+0
        for (i=0;i<n;i++) {
            if (ldByte>=ldMax || ldToken[ldPos++]!="b" elfByte[ldByte++]) reject("load byte")
        }
    }
    if (ldToken[ldPos++]!=")") reject("load syntax")
}
function ldCheckTape(f,name,offset,n,    line,prefix) {
    prefix="def " name " : XTape := "
    if ((getline line < f)!=1 || index(line,prefix)!=1) reject("load field")
    line=substr(line,length(prefix)+1)
    gsub(/[)]/," )",line)
    ldPos=1; ldN=split(line,ldToken," ")
    ldByte=offset; ldMax=offset+n
    ldTree(0)
    if (ldPos!=ldN+1 || ldByte!=ldMax) reject("load extent")
}
function ldFinish(f,    line) {
    if ((getline line < f)!=0) reject("trailing load input")
    close(f)
}
# Neither the type of a shortened claim nor an omitted provider can
# stand in for the proof accepted by the per-module Form checks.
function ldConsole(    f,prefix,line,hits,wired,partNo,prevPart,pieces) {
    f=root "/Brought.form"
    prefix="theorem handedStart : HExports elfBootTarget := "
    while ((getline line < f)>0) {
        if (index(line,prefix)==1) hits++
        if (index(line,"theorem wiredPorts : ODMap := ")==1) wired++
    }
    close(f)
    if (hits!=1) reject("console handoff")
    rxChecked(f,"handedStart")
    if (wired!=1) reject("output services")
    rxChecked(f,"wiredPorts")
    f=root "/Label.form"
    rxLine(f,"import LoadIndex")
    rxLine(f,"import LitIndex")
    rxLine(f,"theorem seenText : LBLabels ldRO ldConstants",1)
    rxDone(f,"seenText")
    f=root "/Spoken.form"
    rxLine(f,"import LitSpoken")
    rxLine(f,"import Positioned")
    rxLine(f,"theorem atBoot : LBSpoken elfBootTarget",1)
    rxDone(f,"atBoot")
    f=root "/Outcome.form"
    rxLine(f,"import LitFinish")
    rxLine(f,"import Positioned")
    rxLine(f,"import LoadRangePC")
    rxLine(f,"theorem atImage : LBAt elfBootTarget ldHead ldRO",1)
    rxDone(f,"atImage")
    f=root "/Landed.form"
    rxLine(f,"import LitUpgrade")
    rxLine(f,"import Positioned")
    rxLine(f,"import LoadRangePC")
    rxLine(f,"theorem reachedImage : LBPlaced ldHead ldRO ldRW ldZ ldEnd elfBootSite elfBootCall elfBootReturn elfBootTarget endPC",1)
    rxDone(f,"reachedImage")
    f=root "/Powered.form"
    rxLine(f,"import OutletUpgrade")
    rxLine(f,"import Positioned")
    rxLine(f,"import LoadRangePC")
    rxLine(f,"theorem poweredImage : ODPlaced ldHead ldRO ldRW ldZ ldEnd elfBootSite elfBootCall elfBootReturn elfBootTarget endPC",1)
    rxDone(f,"poweredImage")
    f=root "/Metered.form"
    rxLine(f,"import Powered")
    rxLine(f,"import MeterFile")
    rxLine(f,"theorem meteredImage : SMPlaced ldHead ldRO ldRW ldZ ldEnd elfBootSite elfBootCall elfBootReturn elfBootTarget endPC",1)
    rxDone(f,"meteredImage")
    f=root "/Charged.form"
    while ((getline line < f)>0 && line~/^import Proof[0-9]+$/) {
        partNo=substr(line,13)+0
        if (partNo<=prevPart || ++pieces>4) reject("price parts")
        prevPart=partNo
    }
    if (!pieces || line!="import Positioned") reject("charge input")
    rxLine(f,"import FootBook")
    rxLine(f,"theorem chargedEntry : FPBook elfBootSite elfBootCall elfBootReturn elfBootTarget",1)
    rxDone(f,"chargedEntry")
    f=root "/Paid.form"
    rxLine(f,"import Powered")
    rxLine(f,"import FootFile")
    rxLine(f,"theorem paidImage : FPPlaced ldHead ldRO ldRW ldZ ldEnd elfBootSite elfBootCall elfBootReturn elfBootTarget endPC",1)
    rxDone(f,"paidImage")
    f=root "/Mirrored.form"
    rxLine(f,"import Paid")
    rxLine(f,"import MirrorFile")
    rxLine(f,"theorem observedImage : MRPlaced ldHead ldRO ldRW ldZ ldEnd elfBootSite elfBootCall elfBootReturn elfBootTarget endPC",1)
    rxDone(f,"observedImage")
    rxChecked(root "/BindMirrorFull.form","boundMirrorFull")
    rxChecked(root "/BindMirrorPromote.form","boundMirrorPromote")
    rxChecked(root "/BindMirrorLink.form","boundMirrorLink")
    rxChecked(root "/BindTickKernel.form","boundTickKernel")
    rxChecked(root "/BindFootRates.form","boundFootRates")
    rxChecked(root "/BindFootTogether.form","boundFootTogether")
    rxChecked(root "/BindFootAdmit.form","boundFootAdmit")
    rxChecked(root "/BindFootAfter.form","boundFootAfter")
    rxChecked(root "/BindFootCheck.form","boundFootCheck")
    rxChecked(root "/BindFootLift.form","boundFootLift")
    rxChecked(root "/BindFootLink.form","boundFootLink")
    rxChecked(root "/BindMeterStart.form","boundMeterStart")
    rxChecked(root "/BindMeterLift.form","boundMeterLift")
    rxChecked(root "/BindMeterLink.form","boundMeterLink")
    rxChecked(root "/BindOutletPrepare.form","boundOutletPrepare")
    rxChecked(root "/BindOutletPair.form","boundOutletPair")
    rxChecked(root "/BindOutletStart.form","boundOutletStart")
    rxChecked(root "/BindOutletEngine.form","boundOutletEngine")
    rxChecked(root "/BindOutletObserve.form","boundOutletObserve")
    rxChecked(root "/BindLitSupply.form","boundLitSupply")
    rxChecked(root "/BindLitPackage.form","boundLitPackage")
    rxChecked(root "/BindLitTools.form","boundLitTools")
    rxChecked(root "/BindLitInitialize.form","boundLitInitialize")
    rxChecked(root "/BindLitDispatch.form","boundLitDispatch")
    rxChecked(root "/BindHeadMap.form","boundHeadMap")
    rxChecked(root "/BindHeadAssemble.form","boundHeadAssemble")
    rxChecked(root "/BindHeadLaunch.form","boundHeadLaunch")
    rxChecked(root "/BindSpanGuards.form","ctBuild")
    rxChecked(root "/BindHeadResult.form","hFromWords")
    rxChecked(root "/BindHeadResult.form","boundHeadResult")
    rxChecked(root "/BindHeadKernel.form","boundHeadKernel")
    print "Form: checked print and halt on the native output bank"
    print "Form: checked loaded console strings and entry handoff"
}
function verifyLoad(    f,data,args,params,total) {
    f=root "/LoadRangePC.form"
    rxLine(f,"import Octets")
    rxLine(f,"def ldHead : XTape := " rxPc(elfHead))
    rxLine(f,"def ldHE : XTape := " rxPc(elfEnd))
    rxLine(f,"def ldRO : XTape := " rxPc(elfRO))
    rxLine(f,"def ldRE : XTape := " rxPc(elfLimit))
    rxLine(f,"def ldRW : XTape := " rxPc(elfRW))
    rxLine(f,"def ldZ : XTape := " rxPc(elfZero))
    rxLine(f,"def ldEnd : XTape := " rxPc(elfStop))
    rxLine(f,"def endPC : XTape := " rxPc(textHi))
    ldFinish(f)
    f=root "/LoadIndex.form"
    rxLine(f,"import LoadRangePC")
    ldCheckTape(f,"ldHeader",0,elfEnd-elfHead)
    ldCheckTape(f,"ldConstants",elfDelta+elfRO,elfLimit-elfRO)
    ldCheckTape(f,"ldSeed",elfData+elfRW,elfZero-elfRW)
    ldFinish(f)
    data="ldHead ldHeader ldHE ldRO ldConstants ldRE ldRW ldSeed ldZ ldEnd"
    params=data " endPC"
    f=root "/Loaded.form"
    rxLine(f,"import LoadIndex")
    rxLine(f,"import LoadMap")
    rxLine(f,"theorem ldHeaderCopied : RXChain ldHead ldHeader ldHE rxNone rxNone",1)
    rxLine(f,"theorem ldConstantsCopied : RXChain ldRO ldConstants ldRE rxNone rxNone",1)
    rxLine(f,"theorem ldSeedCopied : RXChain ldRW ldSeed ldZ rxNone rxNone",1)
    rxLine(f,"theorem prepared : LDData " params,1)
    rxLine(f,"theorem preparedAt (P : XTape -> XTape -> XTape -> Prop)")
    rxLine(f,"    (use : forall (x y v : XTape), LDData ldHead x ldHE ldRO y ldRE ldRW v ldZ ldEnd endPC -> P x y v) :")
    rxLine(f,"    P ldHeader ldConstants ldSeed",1)
    rxDone(f,"preparedAt")
    rxChecked(f,"prepared")
    rxChecked(f,"ldHeaderCopied"); rxChecked(f,"ldConstantsCopied"); rxChecked(f,"ldSeedCopied")
    args="elfBootSite elfBootCall elfBootReturn elfBootTarget edgePC endPC"
    f=root "/Complete.form"
    rxLine(f,"import LoadRelease")
    rxLine(f,"import LoadRangePC")
    rxLine(f,"import Positioned")
    rxLine(f,"def edgePC : XTape := " rxPc(rxSplit))
    rxLine(f,"theorem installedFile (ldHeader ldConstants ldSeed : XTape) : LDData " params \
        " -> SABundle " args " -> LDLink -> LDBundle " data " " args,1)
    rxDone(f,"installedFile")
    rxChecked(root "/BindLockProof.form","boundLockProof")
    rxChecked(root "/BindLoadLink.form","boundLoadLink")
    ldConsole()
    total=elfEnd-elfHead+textHi-textLo+elfLimit-elfRO+elfZero-elfRW
    print "Form: checked 4 PT_LOAD ranges, " total " file bytes, " elfStop-elfZero " zero bytes"
}
