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
# Lift each in-bundle membership to the very script passed to gReleased.
function tag(i) { return i==8 ? "(ig8 elfBootTarget)" : "ig" i }
function lens(a,b,i,    m,l,r,child) {
    if (a==b) {
        if (key[a]!=panel[i]) fail()
        return "Focus" i
    }
    m=int((a+b)/2)
    l=panel[i]<=key[m]
    child=l ? lens(a,m,i) : lens(m+1,b,i)
    return "(" (l ? "iLeft" : "iRight") " " tree(a,m) " " tree(m+1,b) " " tag(i) " " child ")"
}
function opening(result,    line,n,f,i,args,joins) {
    while ((getline line < selected)>0) {
        if (split(line,f," ")!=2 || f[1]<1 || f[1]>16 || (f[1] in panel)) fail()
        panel[f[1]]=f[2]; n++
    }
    close(selected)
    if (n!=16 || file!=1) fail()
    for (i=1;i<=count;i++) { args=args " part" key[i]; joins=joins " Gather" key[i] }
    print "theorem entryOpened (" substr(args,2) " : GScript)"
    for (i=1;i<=count;i++) print "    (Gather" key[i] " : GValid part" key[i] ")"
    for (i=1;i<=16;i++) print "    (Focus" i " : IFocus part" panel[i] " " tag(i) ")"
    print "    : IFile " result " elfBootTarget := iFile " result " elfBootTarget"
    print "      (Delivered1" args joins ")"
    for (i=1;i<=16;i++) print "      " lens(1,count,i)
}
# The instruction-level proof uses all and only the same GValid cuts.
# Its result index must agree with Delivered, even on a one-part file.
function stepping(result,    i) {
    printf "theorem Stepped%d (",file > steps
    for (i=1;i<=count;i++) printf "part%d ",key[i] > steps
    print ": GScript)" > steps
    for (i=1;i<=count;i++) print "    (Gather" key[i] " : GValid part" key[i] ")" > steps
    print "    : IXProgram " result " := ixProgram " result " " proof(1,count) > steps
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
    stepping(result)
    if (kernel) opening(result)
    count=0
}
BEGIN {
    if (!steps) fail()
    print "import TickFile\nimport GatherJoin" > steps
    if (kernel) print "import GatherKernel\nimport InLink\nimport Positioned"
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
