# Independently replay the cut interfaces, not the proof terms. For each
# ELF start with the original quotes and the price schedule. Require the
# exact six-field indices in the leaves, then each of those leaves once
# in the ordered Gather judgments, then those judgments once in the file
# theorem. Reconcile the resulting names with the actual checker logs.
function bad(what) {
    print "incomplete machine evidence: " what > "/dev/stderr"
    failed=1; exit 1
}
function tag(i) { return i==8 ? "(ig8 elfBootTarget)" : "ig" i }
function fields(expr,v) {
    sub(/ := .*/,"",expr)
    gsub(/[()]/," ",expr)
    gsub(/gTree /,"",expr)
    return split(expr,v," ")
}
FILENAME==ARGV[1] {
    if (NF!=2 || $2<1 || $1<$2) bad("image extent")
    claims[++files]=$1; rows[files]=$2+2*kernel; total+=$1
    next
}
FILENAME==ARGV[2] { priced[$1]=1; next }
FILENAME==ARGV[3] {
    if (!within) fileId++
    if ($1!="theorem" || $2!="Bound" (++within) || $3!=":") bad("image claim")
    i=($2 in priced) ? ++paid : cost+(++plain)
    if ($4=="DReady") {
        if (kernel) {
            rxId[++rxTotal]=i
            rxAt[i]=elfNum(substr($8,2) substr($7,2) substr($6,2))
        }
        owner[i]=fileId; rows[fileId]--
        sub(/^theorem Bound[0-9]+ : DReady /,""); sub(/ := .*/,"")
        relocation(fileId " Bound" within,i,$0)
        subject[i]="def row" i " : GScript := gMark " $0
    }
    if (within==claims[fileId]) {
        if (rows[fileId]!=0) bad("row total")
        within=0
    }
    next
}
FILENAME~/\/Proof[0-9]+\.form$/ {
    shift(seen)
    if ($1=="def" && $2~/^row[0-9]+$/) {
        if (pending || $0!=subject[seen+1]) bad("row index")
        leaf[++leaves]=seen+1; pending=1
    }
    if ($1=="theorem" && $2~/^Bound[0-9]+$/) {
        seen++
        if ($2!="Bound" seen || pending+0!=((seen in owner) ? 1 : 0)) bad("row order")
        if (pending && ($4!="GValid" || $5!="row" seen || $6!=":=")) bad("row proof")
        pending=0
    }
    next
}
FILENAME~/\/Bundle[0-9]+\.form$/ {
    both()
    if ($1=="def" && $2~/^panel[0-9]+$/) {
        if (!kernel || $0!="def panel" first " : GScript := " quoted || panels[first]++) bad("panel index")
    }
    if ($1=="theorem" && $2~/^Focus[0-9]+$/) {
        id=substr($2,6)+0
        if (!kernel || !panels[first] || id<1 || id>16 || (id in focus) ||
            index($0,"theorem Focus" id " : IFocus panel" first " " tag(id) " := ")!=1) bad("panel selection")
        focus[id]=first
    }
    if ($1!="theorem" || $2!~/^Gather[0-9]+$/) next
    first=leaf[used+1]; file=owner[first]
    if (!file || $2!="Gather" first || $3!=":" || $4!="GValid") bad("bundle index")
    part[++parts]=first
    sub(/^theorem Gather[0-9]+ : GValid /,"")
    quoted=$0; sub(/ := .*/,"",quoted)
    if (kernel) { rxTree[parts]=quoted; rxBegin[parts]=used+1 }
    len=fields($0,v)
    if (!len) bad("empty bundle")
    for (j=1;j<=len;j++) {
        i=leaf[++used]
        if (kernel) rxPart[i]=parts
        if (file!=owner[i] || v[j]!="row" i) bad("bundle leaf")
    }
    next
}
FILENAME~/\/Delivered\.form$/ {
    # No additional assumptions, no missing projections, and the same
    # GValid arguments, tree shape and CALL target as the file release.
    if ($1=="theorem" && $2=="entryOpened") {
        if (!kernel || openFile || delivery!=1 || opening++ || $0!="theorem entryOpened " params) bad("entry binder")
    } else if (opening) {
        if (copied<parts) {
            i=part[++copied]
            if ($0!="    (Gather" i " : GValid part" i ")") bad("entry input")
        } else if (lenses<16) {
            j=++lenses
            if (!focus[j] || $0!="    (Focus" j " : IFocus part" focus[j] " " tag(j) ")") bad("entry focus")
        } else if (!typed) {
            if (index($0,"    : IFile " fileTree " elfBootTarget := ")!=1) bad("entry result")
            typed=1
        } else if ($1=="theorem") bad("extra theorem")
    } else if ($1=="theorem") {
        if (openFile || $2!="Delivered" (++delivery)) bad("file order")
        if (kernel) {
            params="("
            for (j=1;j<=parts;j++) params=params "part" part[j] " "
            params=params ": GScript)"
            if ($0!="theorem Delivered1 " params) bad("file parameters")
        }
        openFile=1; start=inputs
    } else if ($1~/^\(Gather/) {
        i=part[++inputs]
        if (!openFile || owner[i]!=delivery || $0!="    (Gather" i " : GValid part" i ")") bad("file input")
    } else if ($1==":") {
        if (!openFile || $2!=(kernel ? "GReleased" : "GProgram")) bad("file proof")
        sub(/^    : [A-Za-z]+ /,"")
        fileTree=$0; sub(/ := .*/,"",fileTree)
        len=fields($0,v)
        if (!len || len!=inputs-start) bad("file length")
        for (j=1;j<=len;j++) if (v[j]!="part" part[start+j]) bad("file part")
        relative[delivery]=fileTree; stop[delivery]=inputs
        openFile=0
    }
    next
}
# The second consumer supplies IXProgram on exactly the file tree used
# by Delivered. Its checker log must contain each application in order.
FILENAME~/\/Stepped\.form$/ {
    if ($1=="import" || !NF) next
    if (!ixOpen) {
        ixFiles++; ixParams="("
        for (j=ixParts+1;j<=stop[ixFiles];j++) ixParams=ixParams "part" part[j] " "
        if (ixFiles>delivery || $0!="theorem Stepped" ixFiles " " ixParams ": GScript)") bad("step parameters")
        ixOpen=1
    } else if (ixParts<stop[ixFiles]) {
        i=part[++ixParts]
        if ($0!="    (Gather" i " : GValid part" i ")") bad("step input")
    } else {
        if (index($0,"    : IXProgram " relative[ixFiles] " := ")!=1) bad("step script")
        ixOpen=0
    }
    next
}
FILENAME~/\/Rebased\.form$/ { absolute(); next }
FILENAME~/\/nodes$/ { need[++k]=$1; next }
$1=="checked" {
    relocated()
    if ($2~/^Stepped[0-9]+$/ && (FILENAME!~/\/Stepped\.form\.log$/ || $2!="Stepped" (++ixDone))) bad("unchecked step file")
    if ($3!="by" || $4!="term") bad("checker log")
    if (FILENAME~/\/Bundle0001\.form\.log$/ && $2~/^z[GN][0-9]+$/ && $2!=need[++nodes]) bad("price node")
    if ($2~/^row[0-9]+$/ && $2!="row" leaf[++named]) bad("unchecked row")
    if ($2~/^Bound[0-9]+$/) {
        if (due || $2!="Bound" (++count)) bad("unchecked claim")
        due=(count<=cost)
    }
    if ($2~/^Weigh[0-9]+$/) {
        if (!due || $2!="Weigh" count) bad("unchecked price")
        fees++; due=0
    }
    if ($2~/^Gather[0-9]+$/ && $2!="Gather" part[++linked]) bad("unchecked bundle")
    if ($2~/^Focus[0-9]+$/ && checked[substr($2,6)+0]++) bad("duplicate projection")
    if ($2=="entryOpened") opened++
    if ($2~/^Delivered[0-9]+$/ && $2!="Delivered" (++done)) bad("unchecked image")
}
END {
    if (failed) exit 1
    if (kernel) {
        if (!typed || opened!=1) bad("unchecked entry")
        for (j=1;j<=16;j++) if (!checked[j]) bad("unchecked projection")
    }
    if (files!=images || fileId!=files || within || !total || total!=n || total!=seen || total!=count ||
        paid+0!=cost || paid+plain!=total || nodes+0!=k+0 || fees+0!=cost || due || pending || openFile ||
        !leaves || named!=leaves || leaves!=used || inputs!=parts || linked!=parts || done!=files || delivery!=files)
        bad("totals")
    if (ixOpen || ixParts!=parts || ixFiles!=files || ixDone!=files) bad("step totals")
    rxChecked(root "/BindFreshFile.form","boundFreshFile")
    rxChecked(root "/BindStreamAll.form","boundStreamAll")
    rxChecked(root "/BindStreamUse.form","boundStreamUse")
    verifyTargets()
    if (kernel) {
        verifyInstall()
        rxChecked(root "/BindPatrolInstall.form","boundPatrolInstall")
        rxChecked(root "/BindPatrolLinked.form","boundPatrolLinked")
        rxChecked(root "/BindPatrolUse.form","boundPatrolUse")
        rxChecked(root "/BindUprightBankMode.form","boundUprightBankMode")
        rxChecked(root "/BindUprightBankOutput.form","boundUprightBankOutput")
        rxChecked(root "/BindUprightBankRandom.form","boundUprightBankRandom")
        rxChecked(root "/BindUprightBankRegisters.form","boundUprightBankRegisters")
        rxChecked(root "/BindUprightBankStrings.form","boundUprightBankStrings")
        rxChecked(root "/BindUprightBankValidation.form","boundUprightBankValidation")
        rxChecked(root "/BindUprightBoard.form","boundUprightBoard")
        rxChecked(root "/BindUprightEquipment.form","boundUprightEquipment")
    }
    print "Form: checked " leaves " instruction leaves in " parts " fragments of " files " image(s)"
    print "Form: checked instruction expansion for " ixDone " image(s)"
    print "Form: checked " count " linked machine propositions"
}
