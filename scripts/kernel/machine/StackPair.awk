# Pair each price with the exact machine proposition it consumes. Do not
# trust the solver to decide which rows need proofs, to choose a caller,
# or to classify a service as a one-word leaf.
function bad(reason) {
    print "machine input: stack " reason > "/dev/stderr"
    failed=1; exit 1
}
FILENAME==ARGV[1] {
    if ($1=="trust") {
        id="pc" $2
        if (id in service) bad("duplicate service")
        service[id]=($2=="kIdle" ? "zIdleCost" : $2=="getEntropy" ? "zTwo" : "zOne")
    }
    if ($1=="proc") procs++
    next
}
FILENAME==ARGV[2] {
    if ($1=="theorem" && $2~/^z[GN][0-9]+$/) {
        id="zP" substr($2,3)
        if (id!=$5 || id in node) bad("duplicate or inconsistent price")
        if ($2~/^zN/) {
            if ($4!="ZNeed" || !($6 in service) || $7!=service[$6]) bad("service cost")
            delete service[$6]
            node[id]="port"
        } else {
            if ($4!="ZGenerated") bad("body cost")
            node[id]="code"
        }
        print $2 > (dir "/nodes")
    }
    next
}
FILENAME==ARGV[3] {
    if ($1!~/^Bound[1-9][0-9]*$/ || $1 in extra || $0!~/^[ A-Za-z0-9_():=]+$/ ||
        $2!~/^(ZEntry|ZVisit|ZHandoff)$/ || node[$3]!="code") bad("invalid receipt")
    if ($2=="ZVisit" && !($4 in node)) bad("absent target")
    id=$1; kind[id]=$2; owner[id]=$3
    sub(/^Bound[0-9]+ /,"")
    extra[id]=$0
    next
}
{
    if ($2!="Bound" FNR || index($0,"\t")) bad("row order")
    role=""
    if ($0~/[ (]sEnter([0-6]|Bare)[ )]/) {
        role="ZEntry"; current=owner[$2]
        if (current in opened) bad("repeated entry")
        opened[current]=1; entries++
    } else if ($0~/[ (]sCall[0-6][ )]/) {
        if ($0~/ xId xId \(sCall0 / && !current) {
            role="ZHandoff"; roots++
        } else {
            role="ZVisit"
        }
    }
    if (role!=kind[$2]) bad("missing or unexpected coverage for " $2)
    if (role=="ZVisit" && owner[$2]!=current) bad("wrong caller")
    if (role) {
        print $0 "\t" extra[$2] > (dir "/priced")
        delete extra[$2]; count++
    } else print $0 > (dir "/plain")
}
END {
    if (failed) exit 1
    for (id in extra) bad("orphan receipt")
    for (id in service) bad("absent service")
    for (id in node) if (node[id]=="code" && !(id in opened)) bad("absent prologue")
    if (roots!=2 || entries!=procs || !entries) bad("incomplete roots or entries")
    print count
}
