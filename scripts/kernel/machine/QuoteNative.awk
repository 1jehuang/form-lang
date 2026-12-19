# Re-read each decoder window from the same loaded ELF octets. End keys
# are inclusive symbols, not the lengths of an alternative byte table.
function nativeFinite(a,n,    half,out,i) {
    if (n>10) {
        half=int(n/2)
        return "(dFiniteJoin " tape(a,half) " " tape(a+half,n-half) " " \
            nativeFinite(a,half) " " nativeFinite(a+half,n-half) ")"
    }
    out="(dFinite" n
    for (i=0;i<n;i++) out=out " b" octet[a+i]
    return out ")"
}
function nativeSite(start,last,view,    a,n,id,loc) {
    if (!(start in nStart) || !(last in nEnd)) reject("missing native extent")
    a=nStart[start]; n=nEnd[last]-a
    if (a<textLo || n<=0 || a+n>entryNext) reject("invalid native extent")
    loc=site(a,n) " " view
    id=++nCount
    print "def strip" id " : NLayout := nSite " loc > mounted
    print "theorem expose" id " : NPhoto strip" id " := nExpose " loc " " nativeFinite(a,n) > mounted
    nLeaf[++nSites]=id
}
# Shape and order must match the *independently* defined native layout.
function nativePair(left,right,    id,args) {
    id=++nCount
    args="strip" left " strip" right
    print "def strip" id " : NLayout := nPair " args > mounted
    print "theorem expose" id " : NPhoto strip" id " := nContrast " args " expose" left " expose" right > mounted
    return id
}
function nativeFold(a,b,tree,    h,l,r) {
    if (a==b) return tree[a]
    h=int((a+b-1)/2)
    l=nativeFold(a,h,tree)
    r=nativeFold(h+1,b,tree)
    return nativePair(l,r)
}
function nativeBank(name,    id) {
    if (nSites<=nPrior) reject("empty native bank")
    id=nativeFold(nPrior+1,nSites,nLeaf)
    print "theorem seen" name " : NPhoto nSlots" name " := expose" id > mounted
    nBank[++nBanks]=id
    nPrior=nSites
}
function nativeProof(    i,id) {
    if (!mounted) reject("missing native proof destination")
    print "import NativeFinal" > mounted
    nativeSite("Setup","Setup","xId xId")
    nativeSite("bootLeaf","bootLeaf","xId xId")
    nativeSite("bootLeafData","bootLeafData","xId xId")
    nativeSite("bootLeafStore","bootLeafStore","xId xId")
    nativeBank("Paging")
    nativeSite("bootPages","bootPages","xId xId")
    nativeSite("bootLong","bootLong","xId xId")
    nativeSite("bootGate","bootGate","xId xId")
    nativeSite("bootFatal","bootFatal","xDrop xArg1")
    nativeBank("Mode")
    for (i=0;i<33;i++) nativeSite("Vector" i,"Vector" i,"xId xId")
    nativeBank("Vectors")
    nativeSite("bootSys","bootSys","xId xId")
    nativeSite("bootTrap","Push","xId xId")
    nativeBank("Saves")
    nativeSite("AfterPush","bootTrap","xId xId")
    nativeSite("bootDispatch","bootDispatch","xId xId")
    nativeSite("bootSnapshot","bootSnapshot","xId xId")
    nativeBank("Router")
    nativeSite("Resume","bootValidate","xKeep kCF")
    nativeSite("kEnter","bootValidate","xArg1 kCF")
    nativeBank("Validation")
    nativeSite("bootPop","bootSlowReturn","kCF xId")
    nativeSite("bootIret","bootSlowReturn","xDrop xId")
    nativeBank("Restore")
    nativeSite("kZero","kFill","xArg2 xDrop")
    nativeSite("kFill","kFill","xArg3 xDrop")
    nativeSite("kCopy","kCopy","xArg3 xDrop")
    nativeSite("kSetWords","kSetWords","xArg3 xDrop")
    nativeSite("kVacant","kVacant","xArg2 xKeep")
    nativeSite("kPrefix","kPrefixDone","xId xKeep")
    nativeSite("kPrefix","kPrefixDone","xArg3 xKeep")
    nativeBank("Strings")
    nativeSite("putByte","putByte","xArg1 xDrop")
    nativeSite("burstBytes","burstBytes","xArg1 xDrop")
    nativeSite("debugBytes","debugBytes","xArg3 xDrop")
    nativeSite("kHalt","kHalt","xArg1 xDrop")
    nativeSite("bootStop","bootStop","xArg0 xDrop")
    nativeSite("kIdle","kIdle","xArg0 xDrop")
    nativeBank("Output")
    nativeSite("kSetGS","kSetBase","xArg1 xDrop")
    nativeSite("kSetFS","kSetBase","xArg1 xDrop")
    nativeSite("kGetGS","bootJoin","xArg0 xKeep")
    nativeSite("kGetFS","bootJoin","xArg0 xKeep")
    nativeSite("kClock","bootJoin","xArg0 xKeep")
    nativeSite("readFault","readFault","xArg0 xKeep")
    nativeSite("kRoot","kRoot","xArg0 xKeep")
    nativeSite("kSwitch","kSwitch","xArg1 xDrop")
    nativeSite("kInvalidate","kInvalidate","xArg1 xDrop")
    nativeSite("kSaveFP","kSaveFP","xArg1 xDrop")
    nativeSite("kLoadFP","kLoadFP","xArg1 xDrop")
    nativeSite("kFlush","kSwitch","xArg0 xDrop")
    nativeBank("Registers")
    nativeSite("getEntropy","getEntropy","xArg2 xArg2")
    nativeSite("entropyWord","entropyWord","xArg2 knC")
    nativeSite("entropyTry","entropyTry","knC knCA")
    nativeSite("entropyBad","entropyBad","xArg2 xKeep")
    nativeSite("entropyHave","entropyHave","knCA knCA")
    nativeSite("entropyByte","entropyByte","knCA knCA")
    nativeSite("entropyOK","entropyOK","xArg2 xKeep")
    nativeSite("wallRead","wallRead","xArg1 xKeep")
    nativeBank("Random")
    if (nSites!=83 || nBanks!=11) reject("incomplete native inventory")
    id=nativeFold(1,nBanks,nBank)
    print "theorem installedNative : NPhoto nLinkedSlots := expose" id > mounted
    print "theorem finiteNative : nLinkedSlots nFinite := nBounds installedNative" > mounted
    print "theorem installedBoard : NService := nStarted finiteNative" > mounted
    print "theorem installedHardware : NFact nLinkedSlots NAvailable := nRecord nLinkedSlots NAvailable installedNative installedBoard" > mounted
    if (close(mounted)) reject("native receipt")
}
