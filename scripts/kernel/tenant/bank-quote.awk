# The ordinary machine checker verifies LOADs, symbol placement, generated
# rows and the raw byte count. Quote the remaining x86 islands, including
# helper entry offsets, and check the *loaded* immutable reference against
# the guest. Only bounded numerical literals enter the fresh proof jobs.
# Input: host, guest, seal, pack (each od -An -v -tx1 then nm -n), spaces.
function fail(s) { bad=1; print "paired image: " s > "/dev/stderr"; exit 1 }
function number(s,    n,i) {
    if (s !~ /^[a-f0-9]+$/) fail("number")
    for (i=1;i<=length(s);i++) {
        n=n*16+index("0123456789abcdef",substr(s,i,1))-1
        if (n>=2^32) fail("range")
    }
    return n+0
}
function hex(n) {
    if (n<0 || n>=2^32 || int(n)!=n) fail("unsigned field")
    return sprintf(" 0x%x",n)
}
function address(img,key,kind) {
    if (!((img,key) in sym) || (kind && type[img,key]!=kind)) fail("symbol " key)
    return sym[img,key]
}
function le(img,p,w,    s) {
    if (p<0 || p>extent[img]-w || w<1 || w>8) fail("short image")
    while (w--) s=s data[img,p+w]
    return s
}
function value(img,p,w) { return number(le(img,p,w)) }
function proof(label,name,args,delta,    i,n,a,ty) {
    n=split(args,a," ")
    if (!n || args !~ /^( 0x[0-9a-f]+)+$/) fail("literal vector")
    for (i=1;i<=n;i++) ty=ty "W64 -> "
    print "theorem bi" label " : BI" name delta args " := fun (P : " ty "Prop) (h : P" args ") => h"
}
function block(img,pc,sizes,    i,n,w,p,s) {
    n=split(sizes,w," "); p=pc-shiftPC[img]
    for (i=1;i<=n;i++) {
        if (pc<entry[img] || pc+w[i]>endPC[img]) fail("non-code byte")
        s=s " 0x" le(img,p,w[i]); p+=w[i]; pc+=w[i]
        raw[img]+=w[i]
    }
    endBlock=pc
    return s
}
function island(img,tag,first,last,sizes,anchors,target,after,    pc,words,n,i,a,delta) {
    pc=address(img,first,"T"); words=block(img,pc,sizes)
    if (endBlock!=address(img,last,"T")) fail(tag " raw extent")
    n=split(anchors,a," ")
    for (i=1;i<=n;i+=2) if (address(img,a[i],"T")!=pc+a[i+1]) fail(tag " helper offset")
    if (target) {
        delta=address(img,target,tag=="Bank"?"R":"T")-(pc+after)
        if (delta<0 || delta>=2^31) fail("relocation")
        delta=hex(delta)
    }
    proof((img==1?"":"Standalone") tag,tag,words,delta)
}
function linuxMap(i,    p) {
    # Second LOAD in the separately checked ELF64 layout.
    p=120
    entry[i]=value(i,p+16,8); shiftPC[i]=entry[i]-value(i,p+8,8)
    if (entry[i]!=address(i,"_start","T") || value(i,p+4,4)!=5) fail("host text")
    endPC[i]=entry[i]+value(i,p+32,8)
}
function reference(    p,a,b,start,n,i) {
    p=176
    a=address(1,"bankReferenceBytes","R"); b=address(1,"bankReferenceEnd","R")
    start=value(1,p+16,8); n=extent[2]
    if (value(1,p,4)!=1 || value(1,p+4,4)!=4 || a<start || b!=start+value(1,p+32,8) ||
        n!=599240 || b-a!=n || address(1,"bankReferenceSize","A")!=n) fail("reference bounds")
    a=a-start+value(1,p+8,8)
    for (i=0;i<n;i++) if (("h" data[1,a+i])!=("h" data[2,i])) fail("different embedded guest")
    p+=56
    if (value(1,p,4)!=1 || value(1,p+4,4)!=6 || value(1,p+32,8)!=0 ||
        value(1,p+16,8)!=address(1,"__bss_start","B") ||
        value(1,p+16,8)+value(1,p+40,8)!=address(1,"_end","B")) fail("writable bounds")
}
function host(    i,first) {
    linuxMap(1); linuxMap(3); linuxMap(4); reference()
    island(1,"Run","_start","fk_3_runNumber","8 2 4 8 4 8 4","fk_5_runSys 26","fk_2_runMain",14)
    island(1,"Bind","fk_1_bindOpen","fk_1_bindRegular","8 5 8 8 8 8 8 3 8",
        "fk_1_bindClose 13 fk_2_bindStat 21 fk_2_bindMap 29 fk_2_bindUnmap 56")
    island(1,"Map","fk_3_vmMapHost","fk_0_vmDevice","8 8 8 3","")
    island(1,"Bank","fk_3_bankCopy","fk_2_portProbe","7 3 4 1","fk_0_bankReference 7","bankReferenceBytes",14)
    island(1,"Fork","fk_1_peerFork","fk_1_peerSlot","8 8 8 8 2 4 8 6","","fk_0_peerLoop",38)
    if (address(1,"peerChild","t")!=address(1,"fk_1_peerFork","T")+33 ||
        address(1,"peerLoop","T")!=address(1,"fk_0_peerLoop","T")) fail("worker entries")
    for (i=1;i<=3;i+=2) {
        island(i,"Seal",i==1?"sealStart":"_start","fk_2_decimal","5 4 8 4 5 8 6 6",
            "fk_3_fetch 21 fk_3_sendBytes 26 fk_3_sealSys 34 fk_3_sealCopy 40","fk_1_seal",9)
        first=i==1?1:4
        island(first,"Pack",i==1?"packStart":"_start","fk_1_complain","8 2 4 8 4 8 8 8 3 8 8 8 5 8 5 8",
            "fk_0_blockPipe 26 fk_2_pathStat 53 fk_2_fileStat 61 fk_1_openInput 69 fk_1_finishFd 82 fk_3_readInput 90 fk_3_writeOutput 95",
            "fk_2_packMain",14)
    }
    if (raw[1]!=345 || raw[3]!=46 || raw[4]!=103) fail("assembly coverage")
}
function fields(tag,labels,    a,i,n,s) {
    n=split(labels,a," ")
    for (i=1;i<=n;i++) s=s hex(address(2,a[i]))
    proof(tag,tag,s)
}
function guest(    p,s,t,k,q,h,trap,restore,sweep,leave,frame,bp,sp) {
    # Multiboot ELF32, second PT_LOAD. Only byte/symbol quotation here.
    p=84
    entry[2]=value(2,p+8,4); shiftPC[2]=entry[2]-value(2,p+4,4)
    endPC[2]=entry[2]+value(2,p+16,4)
    if (value(2,p,4)!=1 || value(2,p+24,4)!=5) fail("guest text")
    fields("Origins","bootSys bootTrap bootDispatch bootSnapshot bootIret fk_1_burstBytes fk_1_kSwitch fk_1_kSaveFP fk_1_kLoadFP fk_1_kernelTrap fk_1_taskSchedule fk_1_taskHandoff")
    fields("Regions","__fk_ro __fk_rw bootUserSP bootTSS bootRoot bootStack arena burstEnabled burstRecord runContext startFrame taskMap deviceRecord _end")
    proof("Syscall","Syscall",block(2,address(2,"bootSys"),"8 8 8 8 2"))
    t=address(2,"bootSnapshot")+24
    proof("Trap","Trap",block(2,t,"8 8 8 4")); trap=t+8
    s=block(2,address(2,"fk_1_burstBytes"),"5")
    s=s block(2,address(2,"fk_1_kSwitch"),"8 6"); proof("Neutral","Neutral",s)
    k=address(2,"fk_1_kernelTrap"); q=address(2,"fk_1_taskSchedule"); h=address(2,"fk_1_taskHandoff")
    s=block(2,k,"8 4"); s=s block(2,k+347,"8 1"); restore=endBlock
    s=s block(2,q,"8 4"); s=s block(2,q+206,"8 1"); sweep=endBlock
    s=s block(2,h,"8 4"); s=s block(2,h+131,"8 8 2"); leave=endBlock
    proof("Chain","Chain",s)
    # 176-byte trap, CALL+PUSH pairs, actual SUB imm8 sizes, final CALL.
    frame=address(2,"arena")-176
    bp=frame-48-value(2,k+7-shiftPC[2],1)-value(2,q+7-shiftPC[2],1)
    sp=bp-value(2,h+7-shiftPC[2],1)-8
    proof("Returns","Returns",hex(sp) hex(bp) hex(trap) hex(restore) hex(sweep) hex(leave) hex(frame))
    # Saved RBPs: the scheduler's at its CALL+PUSH below the trap frame's
    # locals, and the trap's own at its CALL+PUSH below the register frame.
    s=hex(leave) hex(address(2,"arena")) hex(frame-32-value(2,k+7-shiftPC[2],1)) hex(sweep)
    s=s hex(frame) hex(frame-16) hex(restore) hex(frame) hex(trap)
    print "theorem biLinks : BILinks" s " := fun (V R : Type1) (lit : W64 -> V)"
    print "  (at : V -> V -> R -> R) (done : R) (P : R -> Prop) (h : P (bankSkeleton V R lit at done)) => h"
}

# Plain binary numerals. Emit candidate slack and page witnesses, not
# an answer to the non-wrapping arithmetic comparison.
function binary(n,    s,tail) {
    if (n<0 || n>=2^32 || int(n)!=n) fail("non-natural extent")
    for (;n;n=int(n/2)) { s=s "(n" n%2 " "; tail=tail ")" }
    return s "nz" tail
}
function capacities(    i,n,keys,names,a,b,k,sizes,args) {
    names=names "runPolicy runScratchDir runKernel runFd runNumbers runEnvironment runBindings runPack runCommand runSignals"
    names=names " bindState bindInfo bindDirs bindRecords bindIndex bindQueue bindPaths bindGuest bindHost"
    names=names " treeState treeFiles treeOrder treeFrames treeStat watchData vmSlot vmIdentity vmTimer"
    names=names " vmApic rtcData vmCmosSelector wireState wireRecord relayPipe relayBuffer vrSupported vrGuest"
    names=names " vrSpecial vrGeneral image line sealStat sealRanges packStdin archive metadata"
    names=names " probe bankObserved bankBlank bankGeneral bankFloat portDiag portWork portA portB"
    names=names " portAOut portAErr portBOut portBErr bankState bankRegion bankRegisters bankSegmentsA bankSegmentsB"
    names=names " bankRegister hostCode hostProgram peerSetup peerMsrs peerMp volState volHow volStat volHeader volBlock"
    names=names " bankVolumeA bankVolumeB ngGrants ngParse ngPool ngAttempts ngBytes ngPeer ngActual"
    names=names " ngPoll ngMsg peerState peerFpSet peerFpGet peerConfig peerBirth peerSregs peerRegs"
    names=names " imgSource"
    n=split(names,keys," ")
    if (n!=94 || count!=n) fail("reservation count")
    keys[n+1]="_end"
    print "import BankRing" > layout
    for (i=1;i<=n;i++) {
        k=keys[i]
        if (key[i]!=k) fail("reservation order at " k)
        a=address(1,k,"B"); b=address(1,keys[i+1],"B")
        if (i==1 && a!=address(1,"__bss_start","B")) fail("first reservation")
        if (i==2) proof("Policy","Policy",hex(bytes[1]) hex(bytes[2]))
        else if (i>2) {
            sizes=sizes hex(bytes[i])
            if ((i-2)%9==0 || i==n) {
                proof("Sizes" int((i-3)/9),"Sizes" int((i-3)/9),sizes); sizes=""
            }
        }
        print "def ba" i " : N := " binary(a) > layout
        print "def bn" i " : N := " binary(bytes[i]) > layout
        print "def bz" i " : N := " binary(b) > layout
        print "def bp" i " : N := " binary(int(a/4096)) > layout
        print "def bg" i " : N := " binary(b-a-bytes[i]) > layout
        args="ba" i " bn" i " bz" i
        print "theorem bound" i " : Holds (bcFits " args " bp" i " bg" i ") by decide" > layout
        print "theorem room" i " : BCRoom " args " := bcSound " args " bp" i " bg" i " bound" i > layout
    }
    # Each byte queue: a word stored at any masked index ends before the next
    # symbol, though the last indexes reach seven bytes past the ring.
    n=split("portAOut portAErr portBOut portBErr bankState",keys," ")
    for (i=1;i<n;i++) {
        a=address(1,keys[i],"B"); b=address(1,keys[i+1],"B")
        sizes=b-a-4194335; if (sizes<0) fail("queue reach at " keys[i])
        args=binary(a) " bqReach " binary(b) " " binary(int(a/4096)) " " binary(sizes)
        print "theorem ringFits" i " : Holds (bcFits " args ") by decide" > layout
        print "theorem ringHeld" i " : BQStore " binary(a) " " binary(b) " := bqStore " binary(a) " " binary(b) " " binary(int(a/4096)) " " binary(sizes) " ringFits" i > layout
    }
    if (close(layout)) fail("writing capacity proof")
}
BEGIN { for (i=1;i<=9;i++) input[ARGV[i]]=i }
{
    f=input[FILENAME]; img=int((f+1)/2)
    if (f==9) {
        if (NF!=3 || $1!="space" || $3!~/^[1-9][0-9]*$/ || length($3)>10) fail("storage declaration")
        key[++count]=$2; bytes[count]=$3+0
    } else if (f%2) {
        for (i=1;i<=NF;i++) {
            if ($i!~/^[0-9a-f][0-9a-f]$/ || extent[img]>=1048576) fail("dump")
            data[img,extent[img]+0]=$i ""; extent[img]++
        }
    } else {
        if (NF!=3 || (img,$3) in sym || $2!~/^[a-zA-Z]$/ || length($1)!=(img==2?8:16)) fail("symbol table")
        sym[img,$3]=number($1); type[img,$3]=$2
    }
}
END {
    if (bad) exit 1
    print "import BankImage"
    host(); guest(); capacities()
}
