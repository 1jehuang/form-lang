# Extra checks on the SAME leaf numbering, pricing permutation, checked
# bundle and file order as GatherSeal. No relocation in an unpriced row
# or in a second image may silently keep its relative source operation.
BEGIN {
    while ((getline record < fixes)>0) {
        if (split(record,item,"\t")!=3 || (item[1] in literal)) bad("duplicate target")
        literal[item[1]]=item[2]
        listed++
    }
    close(fixes)
}
function relocation(key,id,original,    target) {
    if ((key in literal)!=(original~/[ (]s(Call[0-6]|Jump|Branch|Address)[ )]/)) bad("target coverage")
    if (!(key in literal)) return
    target=literal[key]
    if (target!~/ \(raAbsolute [(]?ra(Call[0-6]|Push|Jump|Test|Data) / ||
        target!~/ \(x8 b[0-9a-f]+ b[0-9a-f]+ b[0-9a-f]+ b[0-9a-f]+ b00 b00 b00 b00\)\) /) bad("target literal")
    dest[id]="def dest" id " : GScript := gMark " target
    targets++
}
function shift(id,    j) {
    if ($1=="def" && $2~/^dest[0-9]+$/) {
        if (!(id in dest) || $0!=dest[id] || written[id]++) bad("target index")
    }
    if ($1=="theorem" && $2~/^Shift[0-9]+$/) {
        if (!written[id] || moved[id]++ ||
            index($0,"theorem Shift" id " : RAPlan row" id " dest" id " := ")!=1) bad("target proof")
        movedId[++moves]=id
    }
}
# Preserve every join, including subtrees without a single signed offset.
function paired(expr,    text,id) {
    while (match(expr,/row[0-9]+/)) {
        id=substr(expr,RSTART+3,RLENGTH-3)+0
        text=text substr(expr,1,RSTART-1) ((id in dest) ? "dest" : "row") id
        expr=substr(expr,RSTART+RLENGTH)
    }
    return text expr
}
function both() {
    if ($1=="theorem" && $2~/^Both[0-9]+$/) {
        if (!first || first!=part[++joined] ||
            index($0,"theorem Both" first " : RAPlan " quoted " " paired(quoted) " := ")!=1) bad("paired bundle")
    }
}
function absolute(    id,j,params,other) {
    if ($1=="import" || NF==0) return
    if (!delivery) bad("totals")
    if (!stage) {
        group++
        params="("
        for (j=ordinary+1;j<=stop[group];j++) params=params "part" part[j] " fixed" part[j] " "
        if (group>delivery || $0!="theorem Absolute" group " " params ": GScript)") bad("absolute binder")
        stage=1
    } else if (ordinary<stop[group]) {
        id=part[++ordinary]
        if ($0!="    (Both" id " : RAPlan part" id " fixed" id ")") bad("absolute input")
    } else if (stage==1) {
        if ($0!="    (release : RARelease)") bad("release law")
        stage=2
    } else {
        other=relative[group]; gsub(/part/,"fixed",other)
        if (index($0,"    : RAFile " relative[group] " " other " := ")!=1) bad("absolute type")
        stage=0
    }
}
function relocated() {
    if ($2~/^dest[0-9]+$/ && $2!="dest" movedId[++nDest]) bad("unchecked target")
    if ($2~/^Shift[0-9]+$/ && $2!="Shift" movedId[++nShift]) bad("unchecked relocation")
    if ($2~/^Both[0-9]+$/ && $2!="Both" part[++nBoth]) bad("unchecked pair")
    if ($2~/^Absolute[0-9]+$/ && $2!="Absolute" (++nAbs)) bad("unchecked absolute file")
}
function verifyTargets() {
    if (listed+0!=targets+0 || moves+0!=listed+0 || nDest+0!=moves+0 || nShift+0!=moves+0 ||
        joined!=parts || ordinary!=parts || nBoth!=parts || stage || group!=files || nAbs!=files)
        bad("relocation totals")
    print "Form: checked " (moves+0) " literal targets in " files " image(s)"
}
