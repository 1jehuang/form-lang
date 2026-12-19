# Quote short chunks and let Form join their endpoint and tape proofs.
# This avoids quadratic source growth for the 166-byte guard cascade.
function exitJoin(id,left,right,a,p,z) {
    print "theorem " id " : HWalk " headPC(a) " " tape(a,z-a) " " headPC(z) " := yAppend " \
        headPC(a) " " tape(a,p-a) " " headPC(p) " " tape(p,z-p) " " headPC(z) " " left " " right > exits
}
function exitWalk(id,a,z,    p) {
    if (z<=a || z-a>229) reject("return span")
    if (z-a<=19) { byteWalk(exits,id,a,z); return }
    p=a+int((z-a)/2)
    exitWalk(id "L",a,p)
    exitWalk(id "R",p,z)
    exitJoin(id,id "L",id "R",a,p,z)
}
function returnProof(    a,b,c,d,p,z) {
    if (!exits) reject("no return receipt")
    print "import ReturnFinal\nimport ReturnAppend" > exits
    a=1049789; b=sym["fk_1_kEnter"]; c=sym["bootValidate"]; d=sym["bootIret"]; p=sym["bootPop"]; z=sym["fk_3_kCopy"]
    if (!(a<b && b<c && c<d && d<p && p<z) || z-a!=229) reject("return blocks")
    exitWalk("exitResume",a,b)
    exitWalk("exitEnter",b,c)
    exitWalk("exitTests",c,d)
    exitJoin("exitStart","exitEnter","exitTests",b,c,d)
    exitJoin("exitHandler","exitResume","exitStart",a,b,d)
    exitWalk("exitClear",d,p)
    exitWalk("exitPop",p,z)
    exitJoin("exitSlow","exitClear","exitPop",d,p,z)
    exitWalk("exitFatal",sym["bootFatal"],sym["bootVectors"])
    exitWalk("exitHalt",sym["fk_1_kHalt"],sym["bootStop"])
    print "theorem returnBytes : YDistance := yDistance exitStart exitHandler exitPop exitSlow exitFatal exitHalt" > exits
    print "theorem installedReturns : YCertified := yVerified returnBytes" > exits
    if (close(exits)) reject("return execution receipt")
}
