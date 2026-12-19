# Reuse the same checked DReady rows by source ordinal. They include
# entire PC, tape, views, effect and write plan, not labels alone.
function tidSlice(name, first, count, index0,    k) {
    for (k=0;k<count;k++) {
        if ((name,first+k) in tidPick) reject("duplicate gettid selector")
        tidPick[name,first+k]=index0+k
    }
}
function tidPlan() {
    tidSlice("kernelTrap",1,9,1)
    tidSlice("kernelTrap",20,1,10)
    tidSlice("linuxCall",1,6,11)
    tidSlice("linuxCall",156,1,17)
    tidSlice("Gate",1,7,18)
    tidSlice("taskTid",1,2,25)
    tidSlice("taskSelf",1,4,27)
    tidSlice("taskTid",3,3,31)
    tidSlice("linuxCall",157,2,34)
    tidSlice("kernelTrap",21,2,36)
    tidSlice("kernelTrap",26,1,38)
    tidSlice("taskComplete",1,7,39)
    tidSlice("taskComplete",9,4,46)
    tidSlice("kernelTrap",27,2,50)
    tidSlice("kernelTrap",30,3,52)
    tidSlice("kernelTrap",36,1,55)
}
function tidSave(body,    k,id) {
    k=++tidIndex[owner]
    if (!((owner,k) in tidPick)) return
    id=tidPick[owner,k]
    if (id in tidRow || body!~/^DReady /) reject("duplicate gettid row")
    tidRow[id]=body; tidAt[id]=start; tidEnd[id]=pc
}
function tidJoin(out,rule,name,prefix,    i,j,a,cuts,keys,rhs) {
    split("9 17 24 33 41 49 55",cuts," ")
    split("Inspect Lookup Table Self Accept Update Leave",keys," ")
    rhs="tProfile " rule
    for (i=1;i<=7;i++) {
        a=name keys[i]
        print "theorem " a " : T" keys[i] "Rows " rule " := t" keys[i] "Rows " rule > out
        while (j<cuts[i]) print "  " prefix (++j) > out
        rhs=rhs " " a
    }
    print "theorem " name " : TProfile " rule " := " rhs > out
}
function tidGlobals(    a,i,k,rhs) {
    split("kernelTrap Gate linuxCall taskTid taskSelf taskComplete arena sigState Gate_Table taskMap",k," ")
    for (i=1;i<=10;i++) {
        if (!(k[i] in sym)) reject("missing gettid symbol")
        rhs=rhs " " headPC(sym[k[i]])
    }
    a=sym["Gate_Table"]+186
    if (a<elfRO || a>=elfLimit) reject("missing gettid selector")
    return rhs " " headPC(a) " b" elfByte[a+elfDelta]
}
function tidProof(    i,a,z,p,kind) {
    if (!tid || !route) reject("no gettid receipt")
    print "import MachineRows\nimport TidDemand\nimport TidProfile\nimport TidGlobals" > tid
    print "import Taken\nimport TidFile" > route
    print "theorem symbolsRead : TGlobals" tidGlobals() " := tGlobals" > tid
    for (i=1;i<=55;i++) {
        if (!(i in tidRow)) reject("missing gettid row")
        print "theorem op" i " : " tidRow[i] > tid
        a=tidAt[i]; z=tidEnd[i]
        if (i==5 || i==20 || i==28 || i==52) {
            byteWalk(route,"whole" i,a,z)
            byteWalk(route,"base" i,a,a+7)
            p=" " headPC(a) " " tape(a,z-a) " " headPC(z) " " tape(a,7) " " headPC(a+7)
            kind=(i==5?"Arena":i==20?"Address":i==28?"Map":"Signals")
            print "theorem span" i " : tr" kind " TDistance := tLengths" p " whole" i " base" i > route
        } else byteWalk(route,"span" i,a,z)
    }
    tidJoin(tid,"TIssued","selected","op")
    tidJoin(route,"TDistance","extents","span")
    print "theorem installedTid : TCertified" tidGlobals() " := tReceipt" tidGlobals() " symbolsRead selected extents" > route
    if (close(tid) || close(route)) reject("gettid receipt output")
}
