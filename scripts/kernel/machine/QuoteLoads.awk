# File and memory extents come only from this ELF's program headers.
# Reuse RXChain for the three other file ranges. A 600 KiB .bss needs
# no unrolling: ldZero covers every point in the half-open zero range.
function loadBlock(o,n,finite,    i,l,t) {
    if (n>10) {
        l=int(n/2)
        t=loadBlock(o,l,0) " " loadBlock(o+l,n-l,0)
        if (finite) t=t " " loadBlock(o,l,1) " " loadBlock(o+l,n-l,1)
        return (finite?"(dFiniteJoin ":"(xJoin ") t ")"
    }
    t=(finite?"(dFinite":"(x") n
    for (i=0;i<n;i++) t=t " b" elfByte[o+i]
    return t ")"
}
function loadChain(a,o,n,    l,t,proof) {
    if (n>80) {
        l=int(n/2)
        proof="(rxConcat " lit(a) " " lit(a+l) " " lit(a+n) " " loadBlock(o,l,0) " " loadBlock(o+l,n-l,0)
        return proof " rxNone rxNone rxNone rxNone " loadChain(a,o,l) " " loadChain(a+l,o+l,n-l) ")"
    }
    t=loadBlock(o,n,0)
    return "(rxPartAt " lit(a) " " t " " lit(a+n) " " loadBlock(o,n,1) " (saSlice " \
        substr(le32(a),1,11) " " byte8(n) " " t " raCount" n "))"
}
function loadExtent(tag,name,last,a,o,b,    f) {
    if (a>=b) reject("empty load")
    print "def " tag " : XTape := " lit(a) > ldRange
    print "def " name " : XTape := " loadBlock(o,b-a,0) > ldIndex
    print "def " last " : XTape := " lit(b) > ldRange
    f=tag " " name " " last " rxNone rxNone"
    print "theorem " name "Copied : RXChain " f " := " loadChain(a,o,b-a) > ldFile
}
function loadGap(a,b) {
    if (a>=b) reject("expected a positive load gap")
    return "(saBefore " substr(le32(a),1,11) " " substr(le32(b-a-1),1,11) ")"
}
function loads(args,    data,params,gaps,f) {
    ldRange="LoadRangePC.form"
    print "import Octets" > ldRange
    ldIndex="LoadIndex.form"; ldFile="Loaded.form"
    print "import LoadRangePC" > ldIndex
    print "import LoadIndex\nimport LoadMap" > ldFile
    loadExtent("ldHead","ldHeader","ldHE",elfHead,0,elfEnd)
    loadExtent("ldRO","ldConstants","ldRE",elfRO,elfRO+elfDelta,elfLimit)
    loadExtent("ldRW","ldSeed","ldZ",elfRW,elfRW+elfData,elfZero)
    print "def ldEnd : XTape := " lit(elfStop) > ldRange
    print "def endPC : XTape := " lit(textHi) > ldRange
    close(ldRange)
    close(ldIndex)
    # lbLabels recognizes the two entire strings, including both NULs.
    # Quote only the suffix as its argument. The result is an assertion
    # about ldConstants itself, not a second copy of the messages.
    if (elfLimit<=elfRO+51) reject("short console data")
    f="Label.form"
    print "import LoadIndex\nimport LitIndex" > f
    print "theorem seenText : LBLabels ldRO ldConstants := lbLabels " loadBlock(elfRO+elfDelta+51,elfLimit-elfRO-51,0) > f
    close(f)
    data="ldHead ldHeader ldHE ldRO ldConstants ldRE ldRW ldSeed ldZ ldEnd"
    params=data " endPC"
    gaps=loadGap(elfEnd,textLo) " " loadGap(textHi,elfRO) " " loadGap(elfLimit,elfRW) " " loadGap(elfZero,elfStop) " " loadGap(elfLimit,elfNum("122000"))
    print "theorem prepared : LDData " params " := ldData " params \
        " ldHeaderCopied ldConstantsCopied ldSeedCopied " gaps > ldFile
    # Pass the exact three non-executable tapes to a universally checked
    # consumer. This avoids expanding the entire kernel service under
    # every byte, while preserving the indices of all four ranges.
    print "theorem preparedAt (P : XTape -> XTape -> XTape -> Prop)" > ldFile
    print "    (use : forall (x y v : XTape), LDData ldHead x ldHE ldRO y ldRE ldRW v ldZ ldEnd endPC -> P x y v) :" > ldFile
    print "    P ldHeader ldConstants ldSeed := use ldHeader ldConstants ldSeed prepared" > ldFile
    close(ldFile)
    f="Complete.form"
    print "import LoadRelease\nimport LoadRangePC\nimport Positioned" > f
    print "def edgePC : XTape := " edge[1] > f
    print "theorem installedFile (ldHeader ldConstants ldSeed : XTape) : LDData " params " -> SABundle " args " -> LDLink -> LDBundle " \
        data " " args " := ldRelease " data " " args > f
    close(f)
    # The consumer types live in Form. Only the common file and CALL
    # indices are instantiated here, never a guessed successful path.
    f="Spoken.form"
    print "import LitSpoken" > f
    print "import Positioned" > f
    print "theorem atBoot : LBSpoken elfBootTarget" \
        " := lbSpoken elfBootTarget" > f
    close(f)
    f="Outcome.form"
    print "import LitFinish" > f
    print "import Positioned" > f
    print "import LoadRangePC" > f
    print "theorem atImage : LBAt elfBootTarget ldHead ldRO" \
        " := lbAt ldHead ldRO" > f
    close(f)
    f="Landed.form"
    print "import LitUpgrade" > f
    print "import Positioned" > f
    print "import LoadRangePC" > f
    print "theorem reachedImage : LBPlaced ldHead ldRO ldRW ldZ ldEnd elfBootSite elfBootCall elfBootReturn elfBootTarget endPC" \
        " := lbPlaced ldHead ldRO ldRW ldZ ldEnd elfBootSite elfBootCall elfBootReturn elfBootTarget endPC" > f
    close(f)
    f="Powered.form"
    print "import OutletUpgrade" > f
    print "import Positioned" > f
    print "import LoadRangePC" > f
    print "theorem poweredImage : ODPlaced ldHead ldRO ldRW ldZ ldEnd elfBootSite elfBootCall elfBootReturn elfBootTarget endPC" \
        " := odPlaced ldHead ldRO ldRW ldZ ldEnd elfBootSite elfBootCall elfBootReturn elfBootTarget endPC" > f
    close(f)
    f="Metered.form"
    print "import Powered" > f
    print "import MeterFile" > f
    print "theorem meteredImage : SMPlaced ldHead ldRO ldRW ldZ ldEnd elfBootSite elfBootCall elfBootReturn elfBootTarget endPC" \
        " := smPlaced ldHead ldRO ldRW ldZ ldEnd elfBootSite elfBootCall elfBootReturn elfBootTarget endPC poweredImage" > f
    close(f)
    f="Paid.form"
    print "import Powered" > f
    print "import FootFile" > f
    print "theorem paidImage : FPPlaced ldHead ldRO ldRW ldZ ldEnd elfBootSite elfBootCall elfBootReturn elfBootTarget endPC" \
        " := fpPlaced ldHead ldRO ldRW ldZ ldEnd elfBootSite elfBootCall elfBootReturn elfBootTarget endPC poweredImage" > f
    close(f)
    f="Mirrored.form"
    print "import Paid" > f
    print "import MirrorFile" > f
    print "theorem observedImage : MRPlaced ldHead ldRO ldRW ldZ ldEnd elfBootSite elfBootCall elfBootReturn elfBootTarget endPC" \
        " := mrPlaced ldHead ldRO ldRW ldZ ldEnd elfBootSite elfBootCall elfBootReturn elfBootTarget endPC paidImage" > f
    close(f)
}
