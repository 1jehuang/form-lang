# Entry.form pages expected form-kernel.work form-kernel.model
# Raw PCs exclude alignment NOPs. Use model instruction boundaries for
# layout only, never observed branch opcodes or immediates for relocation.
function die(s) {
    failed=1
    print "entry linkage: " s > "/dev/stderr"
    exit 1
}
function hex(s, i,v) {
    if (s!~/^[0-9a-f]+$/ || length(s)>8) die("invalid address")
    for(i=1;i<=length(s);i++) v=v*16+index("0123456789abcdef",substr(s,i,1))-1
    return v+0
}
BEGIN {
    if (ARGC!=6) die("wrong arguments")
    op["jb"]=op["jc"]="72"; op["jae"]=op["jnc"]="73"
    op["je"]=op["jz"]="74"; op["jne"]=op["jnz"]="75"
    op["loop"]="e2"
    pc=raw=0
}
FILENAME==ARGV[1] {
    if ($1!="machine") next
    m=$2
    if (data) {
        if (m!~/^\.(balign|word|quad|long|zero|bss|text|globl)$/ && m!~/^[A-Za-z_][A-Za-z_0-9]*:$/) die("unknown data line " $0)
        next
    }
    if (m==".data") { data=1; next }
    if (m~/^\./) {
        if ($0=="machine .text" || $0=="machine .code32" || $0=="machine .code64" || (m==".globl" && NF==3)) next
        if (!pc && ($0=="machine .balign 4" || $0=="machine .long 0x1badb002,3,0xe4524ffb")) next
        if (m~/^\.(b?align)$/ && NF==3 && $3=="16" && !labels[pc] && !align[pc]++) next
        die("unknown directive " $0)
    }
    if (sub(/:$/,"",m)) {
        if (NF!=2 || m!~/^[A-Za-z_][A-Za-z_0-9]*$/ || m in label) die("invalid label " m)
        label[m]=pc; labels[pc]++
        next
    }
    if (m in op) kind[pc]="q"
    else if (m=="jmp") kind[pc]="j"
    else if (m=="ljmp") kind[pc]="J"
    else if (m=="call") kind[pc]="c"
    else if (m!~/^(invlpg|clc|cmpq|shr|wrmsr|movl|fninit|cmp|cld|rdrand|orq|sti|hlt|rep|iretq|pop|push|ltr|pushq|ldmxcsr|rdmsr|or|inb|sysretq|movq|inc|lidt|and|xor|cli|shl|ret|mov|incq|out|outb|fxsave64|lgdt|add|fxrstor64|sub|stc|lea|dec|cpuid|rdtsc|cmova|movzbl|andq|movw|repe|test)$/ || NF>3) die("unknown instruction " $0)
    if (pc in kind) {
        t=$3
        if (m=="ljmp" && !sub(/^\$8,\$/,"",t)) die("wrong selector")
        if (NF!=3 || t!~/^[A-Za-z_][A-Za-z_0-9]*$/) die("unknown target")
        target[pc]=t; mnemonic[pc]=m
    }
    pc++; next
}
FILENAME==ARGV[2] {
    if ($0!~/^BoundPage[0-9]+\.form$/) die("bad unit")
    file[substr($0,10,length($0)-14)+0]=substr($0,1,length($0)-5); next
}
FILENAME==ARGV[3] && /^imPage[0-9]+$/ {
    p=substr($0,7)+0
    if (p in file) unit=file[p]
    if (!unit || (np && p<=start[np])) die("unordered pages")
    start[++np]=p; page[p]=unit; next
}
FILENAME==ARGV[4] && $1=="machine" {
    if (machine++ || $2!="module=1" || $4!~/^effects=[a-zA-Z0-9]+$/) die("wrong tape")
    tape=substr($4,9); next
}
FILENAME==ARGV[4] && $1=="raw" && $2=="kHalt" {
    if (halt++ || $3!="module=1" || !("fk_1_kHalt" in label) || $4!="pc=" label["fk_1_kHalt"]) die("wrong halt export")
}
FILENAME==ARGV[5] && $1=="site" {
    if ($2!=sites++) die("unordered model")
    if ($9!="@raw") {
        if (!done++ && hex($3)!=endaddr) die("bad raw extent")
        if (($9=="kernelStart" || $9=="kernelTrap") && !($9 in proc)) proc[$9]=hex($3)
        next
    }
    if (done || NF!=10 || $10!=raw || raw>=pc || $6!="0" || $7!="0" || $8!~/^[0-9a-f]+$/ || length($8)%2) die("bad raw site " $2)
    a=hex($3)
    if ($2 && a!=endaddr) die("noncontiguous layout")
    endaddr=a+length($8)/2
    if ($4=="v") {
        if (!align[raw] || $5!="i" || endaddr> a+15) die("bad padding")
        pad[raw]+=length($8)/2; next
    }
    if (align[raw] && (a%16 || pad[raw]>=16)) die("wrong alignment")
    if ($4!="-" || $5!=substr(tape,raw+1,1) || (($5~/^[jqJc]$/ || raw in kind) && kind[raw]!=$5)) die("tape mismatch " raw)
    addr[raw]=a
    if (raw in target) {
        site[raw]=$2; bytes[raw]=$8
        while (pi<np && start[pi+1]<=$2) pi++
        if (!pi) die("missing page")
        pg[raw]=start[pi]
    }
    raw++
}
function octets(s, k,r) {
    r="nil"
    for(k=length(s)-1;k>0;k-=2) r="(cons ib" substr(s,k,2) " " r ")"
    return r
}
function emit(i,s, n,p,u,f,x,b,e,h) {
    n=site[i]; p=pg[i]; u=page[p]; f="EntryImage" substr(u,10)
    if (!used[u]++) {
        print f > "entry.units"
        print "import " u > (f ".form")
        print "import SweepSite" > (f ".form")
    }
    if (n-p>255) die("page offset")
    h=sprintf("(sqSite imPage%d ib%02x)",p,n-p)
    x=octets(bytes[i]); b=octets(s); e="(seRaw me_" kind[i] " " b ")"
    print "erBytes" n > (f ".roots")
    print "erSite" n > (f ".roots")
    print "# " mnemonic[i] " " target[i] " -> raw PC " label[target[i]] > (f ".form")
    print "theorem erBytes" n " : Eq NList " x " (seBytes " e ") := trans NList " x " " b " (seBytes " e ") (refl NList " x ") (refl NList " b ")" > (f ".form")
    print "theorem erSite" n " : Eq SeSite " h " " e " := refl SeSite " e > (f ".form")
}
END {
    if (failed) exit 1
    if (!data || !halt || !done || raw!=pc || raw!=length(tape)) die("incomplete raw tape")
    for(i=0;i<pc;i++) if (i in target) {
        t=target[i]; m=mnemonic[i]; k=kind[i]; w=length(bytes[i])/2
        if (k=="c") {
            if (t!=(++calls==1?"kernelStart":"kernelTrap") || !(t in proc) || t in label || w!=5) die("wrong call " t)
            z=proc[t]; s="e8"
        } else {
            if (!(t in label) || !(label[t] in addr)) die("undefined label " t)
            z=addr[label[t]]
            if (k=="J" && w==7) { far++; s="ea" }
            else if (k=="j" && (w==2 || w==5)) { jumps++; s=(w==2?"eb":"e9") }
            else if (k=="q" && (w==2 || (w==6 && m!="loop"))) {
                cond++; s=(w==2?op[m]:"0f8" substr(op[m],2))
            } else die("wrong width " i)
        }
        size=(w==2?1:4); limit=256^size
        d=(k=="J"?z:z-addr[i]-w)
        if (k!="J" && (d< -limit/2 || d>=limit/2)) die("displacement overflow")
        if (d<0) d+=limit
        for(j=0;j<size;j++) { s=s sprintf("%02x",d%256); d=int(d/256) }
        if (k=="J") s=s "0800"
        if ("x" s!="x" bytes[i]) die("wrong transfer at raw PC " i " " s " vs " bytes[i])
        if (k!="c") emit(i,s)
    }
    if (jumps!=43 || cond!=28 || far!=1 || calls!=2) die("incomplete controls")
    print jumps,cond,far,calls > "entry.metrics"
}
