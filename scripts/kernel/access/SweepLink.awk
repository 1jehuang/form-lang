# Input, in order: accepted profile, checked work, ordered unit files,
# page inventory from Coverage.awk, linked model. Reconstruct operands
# without reading the observed instruction tail: use the direct transfer
# *destination's* address, then have Form compare entire SeSite terms on
# the same BoundPage files that carry the byte and production receipts.
function die(message) {
    failed=1
    print "scheduler linkage: " message > "/dev/stderr"
    exit 1
}
function hex(s,  i,n) {
    if (s !~ /^[0-9a-f]+$/ || length(s)>8) die("invalid address")
    n=0
    for (i=1;i<=length(s);i++) n=16*n+index("0123456789abcdef",substr(s,i,1))-1
    return n
}
function byte(n) {
    if (n<0 || n>255 || n!=int(n)) die("byte or page index out of range")
    return sprintf("ib%02x",n)
}
BEGIN {
    cuts[1]="sweep JTSs frame i"
    cuts[2]="scan P_taskSchedule_scan frame i"
    cuts[3]="next JTSn frame i remaining now"
    cuts[4]="active JTSa frame i remaining now t state"
    cuts[5]="skip JTSs2 frame i remaining now"
    roles="taskSelf rseqInterrupt taskRetire taskSave taskHandoff kTicks alarmPoll taskAt taskRestore fifoResume linuxCall taskComplete taskSave procIdle kCheckBudget"
    schedule="taskSchedule"
}
FILENAME==ARGV[1] {
    if ($1=="module") mod=$2
    if ($1=="flow" && $2==schedule) {
        if (mod!="Task" || NF!=4 || $3!="PTS4" || $4!="taskMap") die("wrong schedule flow")
        flow++
    }
    if ($1=="cut" && $2==schedule) {
        ++nc
        binding=$3
        for (i=4;i<=NF;i++) binding=binding " " $i
        if (mod!="Task" || cuts[nc]!=binding) die("wrong schedule cut " $3)
    }
    next
}
FILENAME==ARGV[2] {
    if ($1=="work") proc=$2
    if ($1!="row" || (proc!=schedule && proc!="kernelTrap")) next
    id=proc SUBSEP $2
    for (i=3;i<=NF;i++) {
        split($i,f,"=")
        if (f[1]=="call" && (proc==schedule || f[2]==schedule)) {
            if (proc==schedule) calls=calls (calls?" ":"") f[2]
            else entries++
            call[id]=f[2]
        }
        if (proc!=schedule) continue
        if (f[1]=="branch") branch[id]=f[2]
        if (f[1]=="instructions") {
            if ($2!=rows++) die("unordered schedule work")
            width[$2]=f[2]+0
        }
    }
    next
}
FILENAME==ARGV[3] && /^BoundPage[0-9]+[.]form$/ {
    file[substr($0,10,length($0)-14)+0]=substr($0,1,length($0)-5)
    next
}
FILENAME==ARGV[4] && /^imPage[0-9]+$/ {
    start=substr($0,7)+0
    if (start in file) unit=file[start]
    if (!unit || (np && start<=beg[np])) die("unordered pages")
    page[start]=unit
    beg[++np]=start
    next
}
FILENAME==ARGV[5] && $1=="site" {
    i=$2+0
    if (i!=sites++) die("ordinal gap")
    addr[i]=hex($3)
    if (!($9 in first)) first[$9]=i
    id=$9 SUBSEP $10
    if ($9==schedule) {
        if (!($10 in width)) die("unpriced scheduler row")
        if (!used[$10]++) at[$10]=i
    } else if ($9!="kernelTrap" || !(id in call)) next
    if ($5!~/^[cqj]$/) next
    if ($5=="c" && id in call) dest[i]=call[id]
    else if ($5!="c" && id in branch) jump[i]=branch[id]
    else die("unexpected transfer")
    if (covered[id]++) die("duplicate transfer")
    while (pi<np && beg[pi+1]<=i) pi++
    if (!pi) die("missing page")
    p=beg[pi]
    if (!(page[p] in part)) {
        # One previously certified unit per proof root, keeping the normal
        # checker arena bounded even across unit boundaries.
        unitFile="SweepImage" p
        part[page[p]]=unitFile
        print unitFile > "sweep.units"
        print "import " page[p] > (unitFile ".form")
        print "import SweepSite" > (unitFile ".form")
    }
    unitOf[i]=part[page[p]]
    head[i]=sprintf("sqSite imPage%d %s",p,byte(i-p))
    op[i]=$4; tag[i]=$5; to[i]=hex($6); frame[i]=$7+0; seen[i]=$8
    edge[++ne]=i
}
function prove(i,n,  j,z,sz,d,ctor,expct,k,proof,out,observed) {
    if (i in dest) {
        if (!(dest[i] in first)) die("missing target " dest[i])
        z=first[dest[i]]
    } else {
        j=jump[i]+0
        while (j<rows && !width[j]) j++
        if (!(j in at)) die("missing local destination")
        z=at[j]
    }
    if (to[i]!=z || !(i+1 in addr)) die("wrong target at " i)
    sz=addr[i+1]-addr[i]
    d=addr[z]-addr[i+1]
    ctor="se_" op[i]
    if (tag[i]=="c") {
        if (op[i]!="C" || sz!=5) die("not a near call")
    } else if (sz==2) ctor=ctor "Short"
    else if (sz==(tag[i]=="q"?6:5)) ctor=ctor "Near"
    else die("bad jump size")
    sz=(sz==2?1:4)
    if (d < -(256^sz)/2 || d >= (256^sz)/2) die("displacement out of range")
    if (d<0) d+=256^sz
    expct="(io" op[i] tag[i] " (" ctor " " byte(frame[i])
    for (k=0;k<sz;k++) { expct=expct " " byte(d%256); d=int(d/256) }
    expct=expct "))"
    proof="sqEdge" n
    out=unitOf[i]
    print "sqEncoded" n > (out ".roots")
    print proof > (out ".roots")
    print "# site " i " -> " z (i in dest?" " dest[i]:"") > (out ".form")
    # Compare the calculated encoding against the observed bytes first.
    # On a mismatch this is small even when converting the page's full
    # open 64-bit target function would hit the checker's resource limit.
    # The following independent equality still checks the real SeSite.
    if (seen[i]!~/^[0-9a-f]+$/ || length(seen[i])!=2*(addr[i+1]-addr[i])) die("bad observed instruction")
    observed="nil"
    for (k=length(seen[i])-1;k>0;k-=2) observed="(cons ib" substr(seen[i],k,2) " " observed ")"
    print "theorem sqEncoded" n " : Eq NList " observed " (seBytes " expct ") := refl NList " observed > (out ".form")
    print "theorem " proof " : Eq SeSite (" head[i] ") " expct " := refl SeSite " expct > (out ".form")
}
END {
    if (failed) exit 1
    if (flow!=1 || nc!=5 || calls!=roles || entries!=1 || !rows) die("incomplete guest or call inventory")
    for (i=0;i<rows;i++) if (used[i]+0!=width[i]) die("wrong schedule row length")
    for (id in call) if (!covered[id]) die("missing call")
    for (id in branch) if (!covered[id]) die("missing branch")
    for (n=1;n<=ne;n++) prove(edge[n],n)
}
