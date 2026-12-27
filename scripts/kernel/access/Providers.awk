# Group extra site checks by the unit that actually supplies their slab.
# A control-free unit still needs a producer. No producer or obligation is
# chosen by a file glob. all.units lists exactly the additional proof roots.
function fail(why) {
    failed=1
    print "kernel providers: " why > "/dev/stderr"
    exit 1
}
FILENAME==ARGV[1] {
    if (last) fail("extra leaf")
    if ($0=="BoundWhole.form") {last=1; next}
    if ($0!~/^BoundUnit(0|[1-9][0-9]*)[.]form$/) fail("unknown leaf")
    id=substr($0,10,length($0)-14)
    if (n ? id+0<=ids[n]+0 : id!="0") fail("leaf order")
    ids[++n]=id
    have[id]=1
    next
}
{
    if ($0!~/^(Entry|Sweep)Image[0-9]+$/ || seen[$0]++) fail("invalid control")
    input=$0 ".form"
    if ((getline line < input)!=1 || line!~/^import BoundPage[0-9]+$/) fail("unbound control")
    close(input)
    id=substr(line,17)
    if (!(id in have)) fail("unknown provider " id)
    extra[id]=extra[id] " " $0
}
END {
    if (failed || !last || n<2 || n>=1024) exit 1
    for (i=1;i<=n;i++) {
        id=ids[i]
        file="Evidence" id ".form"
        print "import Grammar" id > file
        if (i==1) print "import BootActual" > file
        else if (id==402 || id==862 || id==5643 || id==6109 || id==7497 || id==7971) print "import Window" id > file
        else print "import BoundUnit" id > file
        m=split(extra[id],a," ")
        for (j=1;j<=m;j++) print "import " a[j] > file
        close(file)
        print id extra[id]
    }
}
