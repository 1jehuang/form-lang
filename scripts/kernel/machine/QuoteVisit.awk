# The complete user-to-kernel handoff. Vector slots include all padding;
# bootTrap is split exactly where the RAM save gives way to the PIC test.
# Requote each actual byte. A correct length alone would not suffice.
function visitProof(    i,a,k,atpc,nextpc,d,code,target,vectors,steps) {
    atpc=1049784; nextpc=atpc+5; k=sym["fk_1_kernelTrap"]
    if (!visit || entry["kernelTrap"]!=k || k<nextpc || k-nextpc>=65536)
        reject("unsupported trap handoff")
    print "import RoundDoor" > visit
    for (i=0;i<33;i++) {
        a=1049120+i*16
        byteWalk(visit,"trap" i,a,a+16)
        vectors=vectors " trap" i
    }
    byteWalk(visit,"trap33",1049648,1049682)
    byteWalk(visit,"trap34",1049682,1049706)
    byteWalk(visit,"trap35",1049706,1049741)
    byteWalk(visit,"trap36",1049741,1049757)
    byteWalk(visit,"trap37",1049757,atpc)
    byteWalk(visit,"trap38",atpc,nextpc)
    split(le32(k-nextpc),d," ")
    code=tape(atpc,5); target=headPC(k)
    print "theorem trapTarget : QCallSite " code " " target " := qBranch " d[1] " " d[2] > visit
    print "theorem trapVectors : QVDistance := qVDistance" vectors > visit
    for (i=33;i<=38;i++) steps=steps " trap" i
    print "theorem trapEntry : QRDistance " code " := qRDistance " code steps > visit
    print "theorem installedTraps : QCertified " code " " target " := qVerified " code " " target " trapTarget trapVectors trapEntry" > visit
    print "theorem installedCall : WService " code " := wDoor " code " installedTraps" > visit
    if (close(visit)) reject("trap execution receipt")
}
