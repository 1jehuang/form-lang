# The same ordered partition of each input ELF supplies both scripts.
# BothN is the complete checked paired subtree, not a set of targets.
function fail() { print "incomplete machine evidence: relocation table" > "/dev/stderr"; failed=1; exit 1 }
function tree(a,b,tag,    m) {
    if (a==b) return tag key[a]
    m=int((a+b)/2)
    return "(gTree " tree(a,m,tag) " " tree(m+1,b,tag) ")"
}
function proof(a,b,    m) {
    if (a==b) return "Both" key[a]
    m=int((a+b)/2)
    return "(raJoin " tree(a,m,"part") " " tree(m+1,b,"part") " " tree(a,m,"fixed") " " tree(m+1,b,"fixed") " " proof(a,m) " " proof(m+1,b) ")"
}
function release(    i,result) {
    if (!count) fail()
    printf "theorem Absolute%d (",file
    for (i=1;i<=count;i++) printf "part%d fixed%d ",key[i],key[i]
    print ": GScript)"
    for (i=1;i<=count;i++) print "    (Both" key[i] " : RAPlan part" key[i] " fixed" key[i] ")"
    result=tree(1,count,"part") " " tree(1,count,"fixed")
    print "    (release : RARelease)"
    print "    : RAFile " result " := release " result " " proof(1,count)
    count=0
}
BEGIN { print "import RelTrees\nimport RelContract" }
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
