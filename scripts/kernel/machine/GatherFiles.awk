# A cut for each checked Gather subtree, in order. Each appears once in
# the result index as well as once in the proof. Keep files disjoint even
# when their row proofs share a checker invocation.
function fail() { print "incomplete machine evidence: file table" > "/dev/stderr"; failed=1; exit 1 }
function tree(a,b,    m) {
    if (a==b) return "part" key[a]
    m=int((a+b)/2)
    return "(gTree " tree(a,m) " " tree(m+1,b) ")"
}
function proof(a,b,    m) {
    if (a==b) return "Gather" key[a]
    m=int((a+b)/2)
    return "(gJoin " tree(a,m) " " tree(m+1,b) " " proof(a,m) " " proof(m+1,b) ")"
}
function release(    i,result,input) {
    if (!count) fail()
    printf "theorem Delivered%d (",file
    for (i=1;i<=count;i++) printf "part%d ",key[i]
    print ": GScript)"
    for (i=1;i<=count;i++) print "    (Gather" key[i] " : GValid part" key[i] ")"
    result=tree(1,count)
    input="gProgram " result " " proof(1,count)
    if (kernel) print "    : GReleased " result " := gReleased " result " (" input ")"
    else print "    : GProgram " result " := " input
    count=0
}
BEGIN {
    if (kernel) print "import GatherKernel"
    print "import GatherJoin"
    print "import GatherFile"
}
{
    if (NF!=4 || $2<=last || $3<$2 || $4<1) fail()
    if ($1!=file) {
        if ($1!=file+1) fail()
        if (file) release()
        file++
    }
    key[++count]=$2; last=$3
}
END { if (failed) exit 1; release() }
