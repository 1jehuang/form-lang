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
# Require the architecture to bind exactly these plans and operands.
# The ordered roles include calls on alternate, not only successful, paths.
function slot(n) { return n<256?byte(n):"(iDigit " slot(int(n/256)) " " byte(n%256) ")" }
function track(name,plan,callees) {
    plans[name]="flow " name " " plan
    roles[name]=callees
}
BEGIN {
    cuts[1]="sweep JTSs frame i"
    cuts[2]="scan P_taskSchedule_scan frame i"
    cuts[3]="next JTSn frame i remaining now"
    cuts[4]="active JTSa frame i remaining now t state"
    cuts[5]="skip JTSs2 frame i remaining now"
    schedule="taskSchedule"
    track(schedule,"PTS4 taskMap","taskSelf rseqInterrupt taskRetire taskSave taskHandoff kTicks alarmPoll taskAt taskRestore fifoResume linuxCall taskComplete taskSave procIdle kCheckBudget")
    track("taskAt","PTA taskMap","")
    track("taskSelf","PTS taskMap","")
    track("taskRestore","PTR taskMap tlsState sigState memState nsState arena fdStore",
          "kRoot kSwitch kSetFS kSetGS kCopy kCopy kCopy kLoadFP kCopy kCopy kCopy kCopy")
    # The entry only passes its cursor to the one cut that carries the plan.
    track("taskHandoff","arena bootRoot : j1 x1","kSwitch burstBytes bankReady kFinish kHalt")
}
FILENAME==ARGV[1] {
    if ($1=="trust" || $1=="proc") {
        if ($2 in kind) die("duplicate architecture name")
        kind[$2]=$1
        if ($1=="proc") for (i=5;i<=NF;i++) {
            if (allowed[$2,$i]++) die("duplicate callee")
        }
    }
    if ($1=="module") mod=$2
    if ($1=="flow" && ($2 in plans)) {
        if (mod!="Task" || $0!=plans[$2]) die("wrong schedule flow " $2)
        flow[$2]++
    }
    if ($1=="cut" && $2==schedule) {
        ++nc
        binding=$3
        for (i=4;i<=NF;i++) binding=binding " " $i
        if (mod!="Task" || cuts[nc]!=binding) die("wrong schedule cut " $3)
    }
    if ($1=="cut" && $2!=schedule && ($2 in plans)) {
        if (mod!="Task" || $0!="cut taskHandoff again P_taskHandoff i") die("wrong schedule cut " $3)
        again++
    }
    next
}
FILENAME==ARGV[2] {
    # The supervisor has one machine tape. Its PCs count instructions,
    # not linker padding. Resolve raw calls from the authenticated exports,
    # never by reading the target from the same call being checked.
    if ($1=="machine") {
        if (machine++ || $2!="module=1" || $4!~/^effects=[A-Za-z0-9]+$/) die("wrong machine tape")
        tape=substr($4,9)
    }
    if ($1=="raw") {
        if (NF!=4 || $3!="module=1" || $4!~/^pc=[0-9]+$/) die("wrong raw export")
        pc=substr($4,4)+0
        if (pc>=length(tape) || (pc in symbol) || exported[$2]++) die("ambiguous raw export")
        if (kind[$2]!="trust") die("unknown export")
        symbol[pc]=$2
    }
    if ($1=="work") {
        proc=$2
        if (kind[proc]!="proc" || ledger[proc]++) die("unexpected work")
    }
    if ($1!="row") next
    id=proc SUBSEP $2
    for (i=3;i<=NF;i++) {
        split($i,f,"=")
        if (f[1]=="call") {
            if (proc in plans) calls[proc]=calls[proc] (calls[proc]?" ":"") f[2]
            else if (proc=="kernelTrap" && f[2]==schedule) entries++
            if (id in call) die("duplicate call")
            invoked[proc,f[2]]=1
            call[id]=f[2]
        }
        if (f[1]=="ops") ops[id]=f[2]
        if (f[1]=="effects") effects[id]=f[2]
        if (f[1]=="branch") {
            if (f[2]!~/^[0-9]+$/) die("invalid branch row")
            if (id in branch) die("duplicate branch")
            branch[id]=f[2]
        }
        if (f[1]=="instructions") {
            if ($2!=rows[proc]++ || f[2]!~/^[0-9]+$/) die("unordered schedule work")
            width[id]=f[2]+0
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
    if ($9=="@raw") {
        if ($10!=raw+0) die("wrong raw PC")
        if ($4=="v") next
        if ($4!="-" || $5!=substr(tape,$10+1,1)) die("wrong raw instruction")
        if (($10 in symbol)) first[symbol[$10]]=i
        raw++
        if ($5!="c") next
        # Entry tape ABI: boot and trap dispatch, in that order.
        if (++rawCalls>2 || $6!="0" || $7!=0) die("unexpected raw call")
        dest[i]=(rawCalls==1?"kernelStart":"kernelTrap")
    } else {
        if (kind[$9]!="proc") die("unknown procedure")
        if (!($9 in first)) first[$9]=i
        id=$9 SUBSEP $10
        if (!(id in width)) die("unpriced scheduler row")
        if ($10+0<lastRow[$9]+0) die("unordered model row")
        lastRow[$9]=$10
        if (!used[id]++) at[id]=i
        if (substr(ops[id],used[id],1)!=$4 || substr(effects[id],used[id],1)!=$5) die("wrong row action at " i)
        if ($5!~/^[cqj]$/) next
        if ($5=="c" && id in call) {
            dest[i]=call[id]
            ordinary++
            if (dest[i]=="userOk") probes++
        } else if ($5!="c" && id in branch) {
            home[i]=$9; jump[i]=branch[id]; branches++
        } else die("unexpected transfer")
        if (covered[id]++) die("duplicate transfer")
        if (($9 in plans) || ($9=="kernelTrap" && $5=="c" && dest[i]==schedule)) {
            scheduler[i]=1
            ns++
        }
    }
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
function octets(s,  k,r) {
    r="nil"
    for (k=length(s)-1;k>0;k-=2) r="(cons ib" substr(s,k,2) " " r ")"
    return r
}
function prove(i,n,  j,z,sz,d,ctor,expct,k,proof,out,observed,rebased) {
    if (i in dest) {
        if (!(dest[i] in first)) die("missing target " dest[i])
        z=first[dest[i]]
    } else {
        j=jump[i]+0
        while (j<rows[home[i]] && !width[home[i],j]) j++
        if (!((home[i],j) in at)) die("missing local destination")
        z=at[home[i],j]
    }
    if ((op[i]!="-" && to[i]!=z) || !(i+1 in addr)) die("wrong target at " i)
    sz=addr[i+1]-addr[i]
    d=addr[z]-addr[i+1]
    ctor="se_" op[i]
    if (tag[i]=="c") {
        if ((op[i]!="C" && op[i]!="-") || sz!=5) die("not a near call")
    } else if (sz==2) ctor=ctor "Short"
    else if (sz==(tag[i]=="q"?6:5)) ctor=ctor "Near"
    else die("bad jump size")
    sz=(sz==2?1:4)
    if (d < -(256^sz)/2 || d >= (256^sz)/2) die("displacement out of range")
    if (d<0) d+=256^sz
    if (seen[i]!~/^[0-9a-f]+$/ || length(seen[i])!=2*(addr[i+1]-addr[i])) die("bad observed instruction")
    expct="(io" op[i] tag[i] " (" ctor " " slot(frame[i])
    rebased=substr(seen[i],1,length(seen[i])-2*sz)
    for (k=0;k<sz;k++) {
        expct=expct " " byte(d%256)
        rebased=rebased sprintf("%02x",d%256)
        d=int(d/256)
    }
    expct=expct "))"
    if (op[i]=="-") expct="(seRaw me_c " octets("e8" substr(rebased,3)) ")"
    proof="sqEdge" n
    out=unitOf[i]
    print "sqEncoded" n > (out ".roots")
    print proof > (out ".roots")
    print (scheduler[i]?"# site ":"# transfer ") i " -> " z (i in dest?" " dest[i]:"") > (out ".form")
    # Compare the displacement on literal bytes first. On a mismatch,
    # reducing an open 64-bit target function can exhaust the checker.
    # The second equality still checks the whole encoding (including
    # prefix), and sqEdge projects the real, already certified site.
    observed=octets(seen[i])
    rebased=octets(rebased)
    print "theorem sqEncoded" n " : Eq NList " observed " (seBytes " expct ") := trans NList " \
        observed " " rebased " (seBytes " expct ") (refl NList " observed ") (refl NList " rebased ")" > (out ".form")
    print "theorem " proof " : Eq SeSite (" head[i] ") " expct " := refl SeSite " expct > (out ".form")
}
END {
    if (failed) exit 1
    if (machine!=1 || raw!=length(tape)) die("incomplete machine tape")
    if (nc!=5 || again!=1 || entries!=1) die("incomplete guest or call inventory")
    for (p in plans) {
        if (flow[p]!=1 || calls[p]!=roles[p] || !rows[p] || !(p in first)) die("incomplete guest or call inventory")
        for (i=0;i<rows[p];i++) if (used[p,i]+0!=width[p,i]) die("wrong schedule row length")
    }
    if (rawCalls!=2) die("missing raw call")
    for (p in kind) {
        if (!(p in first) || (kind[p]=="proc"?!ledger[p]:!exported[p])) die("missing procedure " p)
    }
    for (id in width) if (used[id]+0!=width[id]) die("wrong row length")
    for (id in allowed) if (!(id in invoked)) die("missing callee " id)
    for (id in invoked) if (!(id in allowed)) die("unexpected callee " id)
    for (id in call) if ((id in branch) || !covered[id]) die("missing call")
    for (id in branch) if (!covered[id]) die("missing branch")
    # Preserve scheduler diagnostics when multiple edges share a target.
    for (n=1;n<=ne;n++) if (scheduler[edge[n]]) prove(edge[n],n)
    for (n=1;n<=ne;n++) if (!scheduler[edge[n]]) prove(edge[n],n)
    print ns,ne,ordinary,probes,branches,rawCalls > "sweep.metrics"
}
