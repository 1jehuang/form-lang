# Pre-priced proofs come first, and the order inside each class is
# unchanged. The table is a binary tree over all six fields, not an
# index constructed from the row count. Each image has its own tree.
function bad(reason) {
    print "machine input: gather " reason > "/dev/stderr"
    failed=1; exit 1
}
# The head quotation independently fixes these sixteen rows, including
# code bytes, views and masks. Find them by their entire type, not by PC
# or by a fixed offset in the order selected by the pricing pass.
BEGIN {
    changes=dir "/changes"
    while ((getline line < changes)>0) {
        if (split(line,fields,"\t")!=3 || fields[1]!~/^[1-9][0-9]* Bound[1-9][0-9]*$/ || (fields[1] in literal)) bad("relocation")
        literal[fields[1]]=fields[2]; term[fields[1]]=fields[3]
    }
    close(changes)
    if (kernel) {
        head=dir "/Brought.form"
        while ((getline line < head)>0) if (line~/^theorem run[0-9]+ : DReady /) {
            split(line,f," "); id=substr(f[2],4)+0
            sub(/^theorem run[0-9]+ : DReady /,"",line); sub(/ := .*/,"",line)
            if (id<1 || id>16 || (line in watch)) bad("entry row")
            watch[line]=id
        }
        close(head)
        # The other ZHandoff belongs to the interrupt path.
        cold=dir "/Positioned.form"
        while ((getline line < cold)>0) {
            if (sub(/^def elfBootSite : XTape := /,"",line)) origin=line
            if (sub(/^def elfBootCall : XTape := /,"",line)) opcode=line
        }
        close(cold)
        if (!origin || !opcode) bad("handoff")
    }
}
# Select the exact Weigh terms for the initial stack-changing operations.
# The middle LEA costs no words. Match the other three generated
# operations by their complete row keys, not by their node numbers.
function debit(k,fee,    w) {
    if (!charge || debitRow[k] || !split(fee,w," ") || w[2]!~/^zP[0-9]+$/ ||
        w[1]!=(k==0?"ZHandoff":k==10?"ZVisit":"ZEntry")) bad("entry charge")
    debitRow[k]="Weigh" NR; debitNode[k]=w[2]
    if (k==10) debitChild=w[3]
    if (!debitSeen[part]++) debitPart[++debitCount]=part
}
function receipt(    f,i,p,q) {
    p=debitNode[8]; q=debitNode[1]
    if (!p || !q || p!=debitNode[0] || p!=debitNode[10] || q!=debitChild) bad("entry path")
    f=dir "/Charged.form"
    for (i=1;i<=debitCount;i++) print "import " debitPart[i] > f
    print "import Positioned" > f
    print "import FootBook" > f
    print "theorem chargedEntry : FPBook elfBootSite elfBootCall elfBootReturn elfBootTarget" \
        " := fpBook elfBootSite elfBootCall elfBootReturn elfBootTarget " p " " q \
        " " debitRow[0] " " debitRow[8] " " debitRow[10] " " debitRow[1] \
        " (fun (P : XTape -> Prop) (k : P elfBootTarget) => k)" \
        " (fun (P : XTape -> Prop) (k : P hpPuts) => k)" \
        " (zBytes (zSlots " p ") bb0 b00 (zExact (zTimes (zSlots " p ") zEight)))" \
        " (zBytes (zSlots " q ") b10 b00 (zExact (zTimes (zSlots " q ") zEight)))" > f
    close(f)
}
function midpoint(lo,hi,    n) {
    n=hi-lo+1
    return n<=8 ? int((lo+hi)/2) : lo+8*int((n+7)/16)-1
}
function gather(lo,hi,    mid,l,r,j,i,u,v,w,h) {
    if (hi-lo==7) {
        for (i=lo; i<=hi; i++) {
            u=u " " name[i]; v=v " " checked[i]
            w=w " " fixed[i]; h=h " " paired[i]
        }
        links++; j= -links
        name[j]="script" links; checked[j]="joined" links
        print "def " name[j] " : GScript := " ordered(lo,hi) > group
        print "theorem " checked[j] " : GValid " name[j] " := gOctet" u v > group
        fixed[j]="form" links; paired[j]="move" links
        print "def " fixed[j] " : GScript := " absolute(lo,hi) > group
        print "theorem " paired[j] " : RAPlan " name[j] " " fixed[j] " := raOctet" u w h > group
        branch[lo,hi]=name[j]; return j
    }
    if (lo==hi) return lo
    mid=midpoint(lo,hi)
    l=gather(lo,mid); r=gather(mid+1,hi); links++; j= -links
    name[j]="script" links; checked[j]="joined" links
    print "def " name[j] " : GScript := gTree " name[l] " " name[r] > group
    print "theorem " checked[j] " : GValid " name[j] " := gJoin " name[l] " " name[r] " " checked[l] " " checked[r] > group
    fixed[j]="form" links; paired[j]="move" links
    print "def " fixed[j] " : GScript := gTree " fixed[l] " " fixed[r] > group
    print "theorem " paired[j] " : RAPlan " name[j] " " fixed[j] " := raJoin " name[l] " " name[r] " " fixed[l] " " fixed[r] " " paired[l] " " paired[r] > group
    branch[lo,hi]=name[j]; return j
}
function ordered(lo,hi,    mid) {
    if (lo==hi) return "row" serial[lo]
    mid=midpoint(lo,hi)
    return "(gTree " ordered(lo,mid) " " ordered(mid+1,hi) ")"
}
function absolute(lo,hi,    mid) {
    if (lo==hi) return fixed[lo]
    mid=midpoint(lo,hi)
    return "(gTree " absolute(lo,mid) " " absolute(mid+1,hi) ")"
}
# The indices in an IFocus proof are concrete ordered scripts. Share
# subtrees already named by gather, especially in the large bundles.
function subtree(lo,hi) { return ((lo,hi) in branch) ? branch[lo,hi] : ordered(lo,hi) }
function focus(lo,hi,pos,    mid,side,child) {
    if (lo==hi) return "(iTip row" serial[lo] ")"
    mid=midpoint(lo,hi)
    side=pos<=mid ? "iLeft" : "iRight"
    child=pos<=mid ? focus(lo,mid,pos) : focus(mid+1,hi,pos)
    return "(" side " " subtree(lo,mid) " " subtree(mid+1,hi) " row" serial[pos] " " child ")"
}
function flush(    start,end,t,i,k,id,label,key) {
    if (!group) return
    print "import GatherEight\nimport RelEight" > group
    if (spots) print "import InLabels\nimport InFocus\nimport Positioned" > group
    start=first
    while (start<=rows) {
        end=start
        while (end<rows && file[end+1]==file[start]) end++
        t=gather(start,end)
        print "theorem Gather" serial[start] " : GValid " ordered(start,end) " := " checked[t] > group
        print "theorem Both" serial[start] " : RAPlan " ordered(start,end) " " absolute(start,end) " := " paired[t] > group
        print file[start],serial[start],serial[end],end-start+1 > (dir "/sheets")
        if (spots) {
            key=serial[start]
            print "def panel" key " : GScript := " ordered(start,end) > group
            for (k=1;k<=spots;k++) {
                i=spot[k]; id=target[i]; label=id==8 ? "(ig8 elfBootTarget)" : "ig" id
                print "theorem Focus" id " : IFocus panel" key " " label " := " focus(start,end,i) > group
                print id,key > (dir "/selected")
            }
            spots=0
        }
        start=end+1
    }
    close(group)
}
{
    n=split($0,a,"\t"); charge=(NR<=bound)
    if (n!=1+charge || a[1]!~/^theorem Bound[0-9]+ : (DReady|EntryMatch|EntryAt) /) bad("claim")
    $0=a[1]
    if (!kernel && $2=="Bound1") image++
    key=(kernel?1:image) " " $2
    $2="Bound" NR
    if ($4=="DReady") {
        if (split($0,b," := ")!=2 || b[2]!~/^dClaim(Call)? /) bad("row")
        sub(/^theorem Bound[0-9]+ : DReady /,"",b[1])
        sub(/^dClaim/,"gClaim",b[2])
        $0="def row" NR " : GScript := gMark " b[1] "\ntheorem Bound" NR " : GValid row" NR " := " b[2]
        if (charge) {
            if (gsub(/ Bound0 /," (gChecked row" NR " Bound" NR ") ",a[2])!=1) bad("charge")
            $0=$0 "\ntheorem Weigh" NR " : " a[2]
        }
        change=(key in literal)
        if (change!=(b[1]~/[ (]s(Call[0-6]|Jump|Branch|Address)[ )]/)) bad("missing or unexpected relocation")
        if (change) {
            proof=term[key]
            if (gsub(/ Bound0 /," Bound" NR " ",proof)!=1) bad("relocation input")
            $0=$0 "\ndef dest" NR " : GScript := gMark " literal[key] \
                "\ntheorem Shift" NR " : RAPlan row" NR " dest" NR " := " proof
            delete literal[key]; delete term[key]
        }
        row=1
    } else {
        if (charge || !kernel) bad("non-instruction")
        row=0
    }
    if (length($0)>110000) bad("size")
    if (!out || charge!=prev || bytes + length($0) > (charge ? 67000 : 103000)) {
        if (out) close(out)
        if (!group || charge!=prev || parts>=2) {
            flush(); first=rows+1
            group=sprintf("%s/Bundle%04d.form",dir,++groups); parts=0
        }
        part=sprintf("Proof%04d",++files); parts++
        print "import " part > group
        out=dir "/" part ".form"
        print "import MachineRows\nimport GatherRow\nimport RelUse" > out
        if (charge) print "import Rates\nimport StackTable" > out
        else if (kernel) print "import DescriptorBytes\nimport GatePC" > out
        bytes=0; prev=charge
    }
    if (row) {
        if (kernel && index(b[1],origin " " opcode " ")==1) debit(0,a[2])
        rows++; serial[rows]=NR; file[rows]=kernel?1:image
        if (kernel && (b[1] in watch)) {
            id=watch[b[1]]
            if (found[id]++) bad("ambiguous entry row")
            if (id==1 || id==8 || id==10) debit(id,a[2])
            target[rows]=id; spot[++spots]=rows
        }
        name[rows]="row" NR; checked[rows]="Bound" NR
        fixed[rows]=change ? "dest" NR : name[rows]
        paired[rows]=change ? "Shift" NR : "(raKeep row" NR " Bound" NR ")"
    }
    print > out
    bytes+=length($0)+1
}
END {
    if (failed || !rows) exit 1
    flush()
    if (kernel) for (id=1;id<=16;id++) if (!found[id]) bad("omitted entry row")
    if (kernel) receipt()
    for (key in literal) bad("unused relocation")
    print NR
}
