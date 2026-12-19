# Retain the complete checked proposition, including the actual instruction
# bytes. Do not extract literals and pass them to a second decoder.
function pageSave(body,    id) {
    if (owner=="pgLimit") id=++limits
    else if (owner=="pgWalk") id=9+(++walks)
    else return
    if (id in pageRow || id>52 || body!~/^DReady /) reject("duplicate page row")
    pageRow[id]=body; pageAt[id]=start; pageEnd[id]=pc
}
function pageJoin(out,rule,name,prefix,    i,j,a,cuts,keys,rhs) {
    split("9 15 22 28 36 43 52",cuts," ")
    split("Limit Init Index Flags Fix Take Return",keys," ")
    rhs="jProfile " rule
    for (i=1;i<=7;i++) {
        a=name keys[i]
        print "theorem " a " : J" keys[i] "Rows " rule " := j" keys[i] "Rows " rule > out
        while (j<cuts[i]) print "  " prefix (++j) > out
        rhs=rhs " " a
    }
    print "theorem " name " : JProfile " rule " := " rhs > out
    if (close(out)) reject("page receipt output")
}
function pageProof(    i) {
    if (!pages || !sizes || limits!=9 || walks!=43 ||
        pageAt[1]!=sym["fk_2_pgLimit"] || pageAt[10]!=sym["fk_2_pgWalk"])
        reject("missing page procedure")
    print "import MachineRows\nimport PageProfile" > pages
    print "import PageReceipt\nimport Paged" > sizes
    for (i=1;i<=52;i++) {
        if (!(i in pageRow)) reject("missing page receipt")
        print "theorem page" i " : " pageRow[i] > pages
        byteWalk(sizes,"dist" i,pageAt[i],pageEnd[i])
    }
    pageJoin(pages,"JIssued","issued","page")
    pageJoin(sizes,"JDistance","measured","dist")
    print "theorem installedPages : JPaging := jReceipt issued measured" >> sizes
    if (close(sizes)) reject("page execution receipt")
}
