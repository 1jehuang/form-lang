# Quote the actual instruction fragments in the bootstrap resource. No
# assembly translation here: the RHS is the literal Form term. Enumerate
# witnesses by evaluating only its finite operand choices. A successful
# lookup is NOT a proof: imMatch compares the instantiated term with the
# operations on the independently encoded SeImage in Form.
function invalid(s) {
    print "recipe: " s > "/dev/stderr"
    bad=1; exit 1
}
function expand(id,s,word,slots,   key,fixed,a,b,rest,bit,i,name,args) {
    if (s=="qN") {
        i=++options[id]
        name="ir" id "v" i
        for (bit=1;bit<=5;bit++) args=args (index(slots,substr("BCDEX",bit,1)) ? " yes" : " no")
        print "def " name " : LrOps -> LrOps := lrT" id args > terms
        words[id,i]=word; calls[id,i]=name
        return
    }
    if (length(word)>=9 || s !~ /^q[OBCDEX] so_[A-Za-z0-4] /) invalid("invalid fragment " id)
    key=substr(s,2,1); fixed=key=="O"; a=substr(s,7,1); rest=substr(s,9)
    if (!fixed) {
        if (rest !~ /^so_[A-Za-z0-4] /) invalid("missing literal choice " id)
        b=substr(rest,4,1); rest=substr(rest,6)
    }
    if (rest!="qN") {
        if (rest !~ /^\(q[OBCDEX] .*\)$/) invalid("invalid continuation " id)
        rest=substr(rest,2,length(rest)-2)
    }
    if (fixed) expand(id,rest,word a,slots)
    else {
        expand(id,rest,word a,slots key)
        expand(id,rest,word b,slots)
    }
}
# Complete rows only: a prologue and argument homes, a branch, an ALU
# operator between its reads and writeback, a call with optional spill,
# or a single statement. Labels have no linked site. The grammar chooses
# fragment numbers, never a second copy of the operations or their prices.
function sequence(ids,word,pref,suff,   id,i) {
    if (!length(ids)) {
        if (!length(word) || length(word)>9 || word in startOp) invalid("ambiguous row " word)
        startOp[word]=pref; endOp[word]=suff
        return
    }
    id=substr(ids,1,3)+0
    if (!options[id]) invalid("unknown rule " id)
    for (i=1;i<=options[id];i++)
        sequence(substr(ids,4),word words[id,i],pref calls[id,i] " (",suff ")")
}
function fragments(   line,id,entry,args,status) {
    terms="BoundRecipe.form"
    print "import SystemRecipe" > terms
    while ((status=(getline line < recipes))>0) {
        if (line !~ /^(75[3-9]|7[7-9][0-9]|80[0-9]) /) continue
        id=substr(line,1,3)+0
        if (id in options) invalid("duplicate fragment " id)
        entry=substr(line,5)
        print "def lrT" id " : LrRecipe := " entry > terms
        expand(id,entry,"","")
    }
    close(recipes); close(terms)
    if (status<0 || length(options)!=47) invalid("missing instruction fragments")
    entry=753; args=""
    for (id=0;id<=6;id++) {
        sequence(entry); sequence(args "809"); sequence(args "809794")
        entry=entry (754+id); args=args (803+id)
    }
    sequence(771); sequence(772)
    for (id=774;id<=779;id++) sequence("773" id)
    sequence(780); sequence(781)
    for (id=783;id<=793;id++) sequence("782" id "794")
    for (id=795;id<=802;id++) sequence(id)
}
# For the supervisor, launcher, binder and services get the plan directly
# from the compiler ledger, not from the ELF. Linux probes without a work
# stream have the source-checked instruction intervals of LinuxRows instead.
function plans(path,probe,   line,f,n,key,word,p,status) {
    while ((status=(getline line < path))>0) {
        n=split(line,f)
        if (probe) {
            if (n!=7) invalid("bad probe interval")
            key=f[6] SUBSEP f[7]
            program[key]=program[key] f[2]
        } else if (f[1]=="work") p=f[2]
        else if (f[1]=="row") {
            key=p SUBSEP f[2]; word=f[n-1]
            if (p=="" || key in program || !sub(/^ops=/,"",word)) invalid("bad work row")
            if (word!="-") program[key]=word
        }
    }
    close(path)
    if (status<0) invalid("missing source plan")
    for (key in program) if (!(program[key] in startOp)) invalid("no derivation for " program[key])
}
BEGIN { fragments() }
