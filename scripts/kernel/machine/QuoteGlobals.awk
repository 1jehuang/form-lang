# QuoteElf already checked bytes and bounds in disjoint LOADs. Preserve
# declaration order independently in each section across linked units.
function layoutGlobal(name,kind,value) {
    if (name in layoutSeen) reject("duplicate global: " name)
    layoutSeen[name]=1
    if (kind=="string") {
        if (sym[name]!=elfRO+layoutBytes) reject("unexpected string address: " name)
        layoutBytes+=length(value)+1
    } else if (kind=="space") {
        layoutNames[++layoutCount]=name
        layoutSizes[layoutCount]=value+0
    } else reject("unknown reservation: " name)
}
function layoutAlign(p,w) { return p+(w-p%w)%w }
function finishGlobals(kernel,    p,i,name) {
    p=elfZero+0
    if (kernel) {
        # Entry.form reserves TSS and IDT before page-aligned source spaces.
        p=layoutAlign(p,4096)
        if (!("bootTSS" in sym) || sym["bootTSS"]!=p) reject("bootTSS placement")
        p=layoutAlign(p+104,16)
        if (!("bootIDT" in sym) || sym["bootIDT"]!=p) reject("bootIDT placement")
        p+=528
    }
    for (i=1;i<=layoutCount;i++) {
        name=layoutNames[i]
        p=layoutAlign(p,4096)
        if (sym[name]!=p) reject("unexpected space address: " name)
        p+=layoutSizes[i]
    }
    # GNU ld pads BSS to a doubleword. RO also contains linker notes.
    if (layoutAlign(p,8)!=elfStop+0) reject("unexpected zero storage extent")
}
