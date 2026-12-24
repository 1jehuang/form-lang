# Common GNU objdump adapter for linked system rows and pinned Linux tools.
# Callers supply fail(), the row (r) and its instruction offset (n).
# Keep full-width operands as strings, including BindHost entry arithmetic.
function word(x) {
    sub(/^0+/, "", x)
    if (length(x)>16) fail("oversize operand")
    return length(x) ? x : "0"
}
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
