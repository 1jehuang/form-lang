# Link a native system report to the supervisor and quote its work in Form.
# Inputs: report, then global symbols and disassembly on stdin.
function fail(s) {
    print "check-work: " s " (" p ", line " FNR ")" > "/dev/stderr"
    failed=1; exit 1
}
function addr(x) { sub(/^0+/, "", x); return "@" x }
# Keep full-width operands as strings, including BindHost entry arithmetic.
function word(x) {
    sub(/^0+/, "", x)
    if (length(x)>16) fail("oversize operand")
    return length(x) ? x : "0"
}
function bootEnd(x,    i,d,y,carry) {
    carry=26
    for (i=length(x); i>1 || carry; i--) {
        d=carry+(i>1 ? index("0123456789abcdef",substr(x,i,1))-1 : 0)
        y=sprintf("%x",d%16) y; carry=int(d/16)
    }
    return addr(y)
}
function dec(x) { return x ~ /^(0|[1-9][0-9]*)$/ && length(x)<=9 }

# Decode GNU objdump AT&T operands, not just mnemonics: in particular a
# memory operand on arithmetic must never silently become a register tick.
function effect(op,x,  pair,u,v) {
    if (op=="push" && x=="%rbp") return "p"
    if (op=="sub" && x ~ /^\$0x[0-9a-f]+,%rsp$/ && !r && n==2) return "s"
    if (op=="leave" && NF==2) return "l"
    if (op=="ret" && NF==2) return "t"
    if (op=="nop" && NF==2) return "i"
    if (op=="call" && x ~ /^[0-9a-f]+$/) return "c"
    if (op ~ /^j(mp|e|ne|a|ae|b|be)$/ && x ~ /^[0-9a-f]+$/) return op=="jmp" ? "j" : "q"
    if (op=="lea" && x ~ /^-?0x[0-9a-f]+\(%rip\),%rax$/) return "e"
    if (op=="div" && x=="%rcx") return "v"
    if (op ~ /^(add|sub|imul|and|or|xor|cmp)$/ && x=="%rcx,%rax") return "i"
    if (op=="xor" && x=="%edx,%edx") return "i"
    if (op ~ /^(shl|shr)$/ && x=="%cl,%rax") return "i"
    if (op ~ /^(mov|cmovb)$/ && x=="%rdx,%rax") return "i"
    if (op=="mov" && !r && n==1 && x=="%rsp,%rbp") return "i"
    if (split(x,pair,/,/)==2) {
        u=pair[1]; v=pair[2]
        if (op ~ /^(mov|movabs)$/ && u ~ /^\$0x[0-9a-f]+$/ && v in gpr) return "i"
        if (op=="mov" && u in gpr && v ~ /^-0x[0-9a-f]+\(%rbp\)$/) return "w"
        if (op=="mov" && v in gpr && u ~ /^-0x[0-9a-f]+\(%rbp\)$/) return "r"
        if (u ~ /^(-?0x[0-9a-f]+)?\(%rax\)$/) {
            if (op=="movzbq" && v=="%rax") return "1"
            if (op=="movzwq" && v=="%rax") return "2"
            if (op=="mov" && v=="%eax") return "4"
            if (op=="mov" && v=="%rax") return "8"
        }
        if (op=="mov" && v ~ /^(-?0x[0-9a-f]+)?\(%rax\)$/) {
            if (u=="%cl") return "a"
            if (u=="%cx") return "b"
            if (u=="%ecx") return "d"
            if (u=="%rcx") return "h"
        }
    }
    fail("unsupported instruction shape " op " " x " at " a)
}

# Refine the validated effect shape to exactly one linked template.
function template(op,x,t,    pair,u,v,i,d) {
    arg="-"
    if (op in control) { arg=word(x); return control[op] }
    if (op=="lea") {
        if ($4!="#" || $5 !~ /^[0-9a-f]+$/) fail("missing linked lea target")
        arg=word($5); return "P"
    }
    if (NF!=(x=="" ? 2 : 3)) fail("extra operand")
    split(x,pair,/,/); u=pair[1]; v=pair[2]
    if (t=="s") { arg=word(substr(u,4)); return "z" }
    if (t=="r" || t=="w") {
        d=(t=="r" ? u : v); sub(/\(.*/,"",d); arg=word(substr(d,4))
        if (t=="r") return substr("SVYbehk",gpr[v],1)
        i=gpr[u]
        if (i!=7 && v!=sprintf("-0x%x(%%rbp)",8*i)) fail("wrong argument slot")
        return substr("UXadgjm",i,1)
    }
    if (u ~ /^\$/) { arg=word(substr(u,4)); return substr("TWZcfil",gpr[v],1) }
    if (t ~ /^[1248abdh]$/) {
        d=(t ~ /^[1248]$/ ? u : v); sub(/\(.*/,"",d); sub(/0x/,"",d)
        arg=length(d) ? d : "0"
        return substr("nopqrstu",index("1248abdh",t),1)
    }
    if (op=="mov") return u=="%rsp" ? "Q" : "R"
    if (op=="xor" && u=="%edx") return "4"
    if (op in fixed) return fixed[op]
    fail("unsupported template at " a)
}

function claim(f,  v,n,x,y) {
    if (!sub(/^instructions=/,"",$3) || !sub(/^local_frame_bytes=/,"",$4) ||
        !dec($4) || $4%16 || !sub(/^stack_bytes=/,"",$5)) fail("bad work")
    frame[f]=$4+0; name[++priced]=f
    if ($5!="symbolic") {
        if (!dec($5)) fail("bad stack")
        peak[f]=nat($5+0)
    }
    if (NF==6) {
        if (!sub(/^repeat=/,"",$6) || split($6,y,/:/)!=2 || !dec(y[1]) ||
            y[2] !~ /^(next|branch)$/ || !sub(/\*k$/,"",$3) ||
            split($3,x,/\+/)!=2 || !dec(x[1]) || !dec(x[2])) fail("bad affine bill")
        test[f]=y[1]+0; repeatFall[f]=y[2]=="next"
        base[f]=nat(x[1]+0); slope[f]=nat(x[2]+0)
    } else if (NF!=5) fail("bad work fields")
    else if ($3!="symbolic") {
        n=split($3,x,/\.\./)
        if (!dec(x[1]) || n>2 || (n==2 && !dec(x[2]))) fail("bad range")
        base[f]=nat(x[1]+0); upper[f]=nat(x[n]+0)
    }
}

BEGIN {
    split("%rdi %rsi %rdx %rcx %r8 %r9",reg," ")
    reg[7]="%rax"
    for (i in reg) gpr[reg[i]]=i
    control["call"]="C"; control["jmp"]="H"
    control["je"]="I"; control["jne"]="J"; control["jb"]="K"
    control["ja"]="L"; control["jbe"]="M"; control["jae"]="N"
    fixed["push"]="x"; fixed["div"]="F"; fixed["cmovb"]="E"
    fixed["shl"]="1"; fixed["shr"]="2"; fixed["nop"]="v"
    fixed["leave"]="O"; fixed["ret"]="y"
    split("add and cmp imul or sub xor",alu," ")
    for (i in alu) fixed[alu[i]]=substr("ABDGw03",i,1)
}
FILENAME != "-" {
    if ($1=="external") fail("external interface")
    # Raw semantics and assembly digests are checked separately. Bind each
    # exported entry to a distinct instruction on an existing module tape.
    if ($1=="machine") {
        if (p || NF!=4 || !sub(/^module=/,"",$2) || !dec($2) || $2+0<=lastModule+0 ||
            !sub(/^sha256=/,"",$3) || length($3)!=64 || $3 !~ /^[0-9a-f]+$/ ||
            !sub(/^effects=/,"",$4) || $4 !~ /^[a-zA-Z0-9]+$/) fail("bad machine")
        lastModule=$2+0; machineSize[$2]=length($4)
        next
    }
    if ($1=="work" || $1=="raw") {
        p=$2
        if (p !~ /^[A-Za-z_][A-Za-z_0-9]*$/ || p in kind) fail("invalid or duplicate procedure")
        kind[p]=$1
        if ($1=="raw") {
            if (NF!=4 || !sub(/^module=/,"",$3) || !dec($3) || !($3 in machineSize) ||
                !sub(/^pc=/,"",$4) || !dec($4) || $4+0>=machineSize[$3] || rawEntry[$3,$4]++) fail("bad raw")
        } else claim(p)
        next
    }
    if (!NF || (!p && $1!="row")) next
    if ($1!="row" || kind[p]!="work" || !dec($2) || $2+0!=rows[p]+0 ||
        !sub(/^instructions=/,"",$3) || !dec($3)) fail("invalid row")
    r=rows[p]++; k=p SUBSEP r
    start[k]=total[p]+0; total[p]+=$3; cost[k]=$3+0
    i=4
    if ($i ~ /^call=[A-Za-z_][A-Za-z_0-9]*$/) callee[k]=substr($(i++),6)
    if ($i ~ /^next=/) {
        v=substr($(i++),6); if (!dec(v) || v+0!=r+1) fail("bad next")
        falls[k]=1
    }
    if ($i ~ /^branch=/) {
        v=substr($(i++),8); if (!dec(v)) fail("bad branch")
        jump[k]=v+0
    }
    if (i+1!=NF || !sub(/^ops=/,"",$i) ||
        (cost[k] ? length($i)!=cost[k] || $i !~ /^[A-Za-z0-4]+$/ : $i!="-")) fail("bad row ops")
    ops[k]=$(i++)
    if (i!=NF || !sub(/^effects=/,"",$i) ||
        (cost[k] ? length($i)!=cost[k] || $i !~ /^[irw1248abdhctplsjqve]+$/ : $i!="-")) fail("bad row effects")
    tape[k]=$i
    if (!cost[k] && (!falls[k] || k in jump || k in callee)) fail("bad row fields")
    next
}
$0=="DISASSEMBLY" { dis=1; p=""; next }
!dis {
    # BindHost is the only approved trailing machine body. Its seven
    # startup instructions precede fk_4_bindIO; RawWork authenticates
    # both parts end-to-end including this exact entry displacement.
    if ($3=="_start" && $2=="T" && ("bindIO" in kind) && kind["bindIO"]=="raw") boot=addr($1)
    if ($3 !~ /^fk_[0-9]+_/) next
    p=$3; sub(/^fk_[0-9]+_/,"",p); a=addr($1)
    if ($2!="T" || !(p in kind) || p in symbol || a in entry) fail("unexpected or duplicate symbol")
    split($3,parts,"_"); arity[p]=parts[2]+0
    symbol[p]=a; entry[a]=p; next
}
$1 ~ /^[0-9a-f]+:$/ {
    sub(/:$/,"",$1); a=addr($1)
    if (a==boot && boot && symbol["bindIO"]==bootEnd(boot)) p=""
    if (a in entry) { p=entry[a]; seen[p]++; r=0 }
    if (!p) next
    if (kind[p]=="raw") {
        if (a==symbol[p] && $2=="push" && $3=="%rbp") fail("priced prologue marked raw")
        next
    }
    n=count[p]++; pc[p,n]=a
    while (r<rows[p] && n>=start[p,r]+cost[p,r]) r++
    if (r>=rows[p]) fail("extra instruction " a)
    k=p SUBSEP r; op=$2; last=(n+1==start[k]+cost[k])
    tag=effect(op,$3); code=template(op,$3,tag); pos=n-start[k]+1
    if (substr(ops[k],pos,1)!=code) fail("operation mismatch row " r " at " a)
    if (plan!="") print word($1),code,tag,arg,frame[p],p,r > plan
    if (substr(tape[k],pos,1)!=tag) fail("effect mismatch row " r " at " a)
    if (!r) {
        if (cost[k]!=3+arity[p] || !falls[k] || k in jump || k in callee) fail("bad prologue count")
        if (n==0 && op=="push" && $3=="%rbp") next
        if (n==1 && op=="mov" && $3=="%rsp,%rbp") next
        if (n==2 && op=="sub" && $3==sprintf("$0x%x,%%rsp",frame[p])) next
        slot=n-2
        if (slot>0 && slot<=6 && slot*8<=frame[p] && op=="mov" && $3==reg[slot] sprintf(",-0x%x(%%rbp)",slot*8)) next
        fail("frame or argument mismatch " a)
    }
    if (op=="call") {
        if (!(k in callee) || ++calls[k]!=1 || !(callee[k] in symbol) || addr($3)!=symbol[callee[k]]) fail("wrong call " a)
        if (n-start[k]!=arity[callee[k]] || cost[k]>arity[callee[k]]+2) fail("call layout " a)
    } else if (op ~ /^j(mp|e|ne|a|ae|b|be)$/) {
        if (cost[k]!=(op=="jmp" ? 1 : 4)) fail("branch layout " a)
        if (!last || !(k in jump) || (op!="jmp")!=(falls[k]+0)) fail("wrong branch " a)
        target[k]=addr($3)
    } else if (op=="ret") {
        if (!last || falls[k] || k in jump || NF!=2 || prev!="leave" || cost[k]!=3) fail("wrong return " a)
    } else if (op !~ /^(mov|movabs|movzb[lq]|movzw[lq]|lea|add|sub|imul|mul|div|and|or|xor|shl|shr|cmovb|cmp|leave|nop)$/ ||
               (op=="leave" && (falls[k] || k in jump || n+2!=start[k]+cost[k]))) fail("unexpected " op " at " a)
    if (last && !(k in jump) && !falls[k] && op!="ret") fail("missing return")
    prev=op; next
}
END {
    if (failed) exit 1
    if (!priced || !dis) fail("empty closure")
    for (p in kind) {
        if (seen[p]!=1) fail("missing entry")
        if (kind[p]=="raw") continue
        if (!total[p] || count[p]!=total[p]) fail("instruction count mismatch")
        for (r=0;r<rows[p];r++) {
            k=p SUBSEP r
            if (falls[k] && r+1>=rows[p]) fail("fallthrough past end")
            if (k in callee && (!calls[k] || !falls[k] || k in jump)) fail("missing or misplaced call")
            if (k in jump && (!(k in target) || jump[k]>=rows[p] || cost[p,jump[k]]!=0 ||
                              target[k]!=pc[p,start[p,jump[k]]])) fail("branch target mismatch row " r)
        }
    }
    print "import SystemWork"
    print "theorem d0 : WLE 0 0 := wRefl 0"
    for (i=1;i<=priced;i++) quote(name[i])
}

# Quote exactly the linked rows as SystemWork terms. No source-level price
# table here. Hash-cons repeated expressions; sharing does not remove visits.
# Bounds guessed while building a proof term are NOT acceptance conditions:
# the final theorem types use the numbers in the actual report.
function nat(n) {
    if (n < 0 || n > 4096) fail("work witness exceeds supported numeral range")
    return n
}
# A literal elaborates to a Church numeral. Intern large operands once.
function num(n) {
    if (n<=8) return n
    if (!(n in literal)) {
        print "def n" n " : WN := " n
        literal[n]=1
    }
    return "n" n
}
function inc(d,  u,v) {
    if (d in delta) return
    if (d==1) print "theorem d1 : WLE 0 1 := wMore 0 0 d0"
    else {
        u=int(d/2); v=d-u; inc(u); inc(v)
        print "theorem d" d " : WLE 0 " num(d) " := wLeSum " num(u) " " num(v) " d" u " d" v
    }
    delta[d]=1
}
function le(a,b,  d) {
    if (a==b) return "(wRefl " num(a) ")"
    if (a>b) fail("bad range inclusion")
    d=nat(b-a); inc(d)
    return "(wPad " num(d) " " num(a) " d" d ")"
}
function exact(n,  id,u,v) {
    if (n in unit) return unit[n]
    nat(n)
    if (n>1) {
        u=exact(int(n/2)); v=exact(n-int(n/2)); id=compose(u,v,0)
    } else {
        id=++nodes; lo[id]=hi[id]=n
        print "def r" id " : WRun := wExact " n
        print "theorem b" id " : WRange r" id " " n " " n " := " (n ? "wTick 0 wNil" : "wNil")
    }
    unit[n]=id; return id
}
function compose(a,b,fork,  key,id,l,h,op,args,proof) {
    if (!a || !b) fail("missing work expression")
    key=a SUBSEP b SUBSEP fork
    if (key in expr) return expr[key]
    id=++nodes; expr[key]=id
    l=lo[a]+lo[b]; h=hi[a]+hi[b]
    op="wThen"; args="r" a " r" b " " num(lo[a]) " " num(hi[a]) " " num(lo[b]) " " num(hi[b])
    proof=" b" a " b" b
    if (fork) {
        op="wEither"; l=lo[a]<lo[b] ? lo[a] : lo[b]; h=hi[a]>hi[b] ? hi[a] : hi[b]
        proof="wFork " args " " num(l) " " num(h) proof " " le(l,lo[a]) " " le(l,lo[b]) " " le(hi[a],h) " " le(hi[b],h)
    } else proof="wJoin " args proof
    lo[id]=nat(l); hi[id]=nat(h)
    print "def r" id " : WRun := " op " r" a " r" b
    print "theorem b" id " : WRange r" id " " num(l) " " num(h) " := " proof
    return id
}
function visit(k,  a,b) {
    a=exact(cost[k])
    if (k in callee) {
        b=path(callee[k],0)
        a=compose(a,b,0)
    }
    return a
}
function path(f,i,  k,a,b,c) {
    k=f SUBSEP i
    if (k in memo) return memo[k]
    if (active[k]++ || !(k in cost)) fail("cycle or raw call in finite bill")
    a=visit(k)
    if (falls[k]) b=path(f,i+1)
    if (k in jump) {
        c=path(f,jump[k]); b=b ? compose(b,c,1) : c
    }
    if (b) a=compose(a,b,0)
    memo[k]=a; return a
}
# Stop *after* charging the designated test, or at return for the exit leg.
function leg(f,i,stop,  n,k,a,b) {
    for (n=0;n<rows[f];n++) {
        k=f SUBSEP i; b=visit(k); a=n ? compose(a,b,0) : b
        if (lo[a]!=hi[a]) fail("nonexact trip cost")
        if (i==stop) return a
        if (falls[k] && k in jump) fail("second choice in linear bill")
        if (falls[k]) i++
        else if (k in jump) i=jump[k]
        else if (stop==-1) return a
        else break
    }
    fail("bad repeat edge")
}
function linear(f,  i,k,a,b,c,side) {
    i=test[f]; k=f SUBSEP i; side=repeatFall[f]
    if (!falls[k] || !(k in jump)) fail("missing loop test")
    a=leg(f,0,i); b=leg(f,(side ? i+1 : jump[k]),i); c=leg(f,(side ? jump[k] : i+1),-1)
    print "theorem kernelBill_" f " : WLinear r" a " r" b " r" c " " base[f] " " slope[f] " :="
    print "  wLinear r" a " r" b " r" c " " num(lo[a]) " " num(lo[b]) " " num(lo[c]) " b" a " b" b " b" c " (wSame (wAdd " num(lo[a]) " " num(lo[b]) "))"
}
# A stack sample is the local activation alone, or that activation plus
# one active child's sample. Sequential calls and local back edges do not
# accumulate frames. +16: the pushed return address and saved base pointer.
function stack(f,  i,k,a,b) {
    if (f in depth) return depth[f]
    if (entered[f]++ || !(f in frame)) fail("recursive or raw stack")
    a=exact(0)
    for (i=0;i<rows[f];i++) {
        k=f SUBSEP i
        if (k in callee) {
            b=stack(callee[k]); a=compose(a,b,1)
        }
    }
    b=exact(frame[f]+16); depth[f]=compose(b,a,0); return depth[f]
}
function quote(f,  a) {
    if (f in test) linear(f)
    else if (f in base) {
        a=path(f,0)
        print "theorem kernelBill_" f " : WRange r" a " " base[f] " " upper[f] " := b" a
    }
    if (f in peak) {
        a=stack(f)
        print "theorem kernelStack_" f " : WRange r" a " " (frame[f]+16) " " peak[f] " := b" a
    }
}
