# Only literal octets, assembler-independent addresses and already checked
# quotation syntax cross into Form. No source tokens become term names.
# HeadClaims fixes the complete types of the selected rows independently.
function headSave(body,    id) {
    if (owner=="kPuts") id=++putsRows
    else if (owner=="kernelStart") {
        if (++startRows<=6) id=startRows+7
        else if (start>=label[owner,"refuse"] && refusalRows<3) id=14+refusalRows++
    }
    if (!id) return
    if (id in headRow || id>16 || body!~/^DReady /) reject("duplicate entry row")
    headRow[id]=body; headAt[id]=start; headLimit[id]=pc
}
function headPC(at) { return "(x8 " le32(at) " b00 b00 b00 b00)" }
function byteWalk(out,id,a,z,    p,tail,rhs) {
    if (a<textLo || z>textHi || z<=a || z-a>40 || z>=16777216) reject("entry block size")
    # Share the end PC across steps. Each byte and each successor is
    # still checked, but a repeated literal can exhaust the reader.
    rhs="(hWalkEmpty z)"
    for (p=z-1;p>=a;p--) {
        tail=p+1==z?"xEmpty":tape(p+1,z-p-1)
        rhs="(hWalkByte " substr(le32(p),1,11) " b" octet[p] " " tail " z " rhs ")"
    }
    print "theorem " id " : HWalk " headPC(a) " " tape(a,z-a) " " headPC(z) " := let z := " headPC(z) "; " rhs > out
}
function headWalk(id,a,z) {
    byteWalk(head,"step" id,a,z)
    allWalks=allWalks " step" id
}
function headString(name,    a,i,s,c) {
    if (!(name in sym)) reject("missing message")
    a=sym[name]
    for (i=0;i<64 && a+i>=elfRO && a+i<elfLimit;i++) {
        c=elfByte[a+i+elfDelta]; s=s "(xJoin (x1 b" c ") "
        if ("h" c=="h00") {
            s=s "xEmpty"
            while (i-->=0) s=s ")"
            return headPC(a) " " s
        }
    }
    reject("unterminated entry message")
}
function headProof(    i,a,b,c,d,actual,allRows,cold) {
    if (!head || putsRows!=7 || !("kernelStart" SUBSEP "refuse" in label) || refusalRows!=3)
        reject("missing entry procedure")
    a=sym["fk_1_putByte"]; b=sym["fk_1_burstBytes"]
    c=sym["fk_1_kHalt"]; d=sym["bootStop"]
    actual=headPC(sym["fk_1_kernelStart"]) " " headPC(sym["fk_1_kPuts"]) " " site(a,b-a) " " site(c,d-c)
    actual=actual " " headString("banner") " " headString("setupError")
    print "import MachineRows\nimport HeadComplete\nimport InChart\nimport Positioned\nimport OutletMap" > head
    for (i=1;i<=16;i++) {
        if (!(i in headRow)) reject("missing entry receipt")
        print "theorem run" i " : " headRow[i] > head
        allRows=allRows " run" i
        headWalk(i,headAt[i],headLimit[i])
    }
    headWalk(17,a,b); headWalk(18,c,d)
    # The RIP base is after the first seven bytes, not after the spill.
    headWalk(19,headAt[9],headAt[9]+7); headWalk(20,headAt[12],headAt[12]+7)
    print "theorem started : HLocked " actual " := hLock (hClaims" allRows ") (hRanges" allWalks ")" > head
    cold=site(1049094,5) " " headPC(1049099) " " headPC(sym["fk_1_kernelStart"])
    print "theorem handedStart : HExports elfBootTarget := hSeal " actual " started" > head
    print "theorem verifiedStart : HFinal " cold " := hVerified " cold " handedStart" > head
    print "theorem walkedEntry : IChart elfBootTarget := iChart elfBootTarget step8 step9 step10 step1" > head
    if (a>=c || c>=16777216) reject("output port ordering")
    print "theorem wiredPorts : ODMap := fun (Z : Prop) (hold : SABefore hpPrint hpHalt -> ODSteps -> Z) =>" > head
    print "  hold (saBefore " substr(le32(a),1,11) " " substr(le32(c-a-1),1,11) ")" > head
    print "    (fun (P : Prop) (pair : HWalk hpPrint entryputByte hpAfterPrint -> HWalk hpHalt entrykHalt hpAfterHalt -> P) => pair step17 step18)" > head
    if (close(head)) reject("entry certificate output")
}
