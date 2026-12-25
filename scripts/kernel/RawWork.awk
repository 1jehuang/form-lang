# Closed encoding dictionary for the four audited machine digests. Each row
# consumes one decoded instruction, including unreachable alignment NOPs
# (empty tag). Fixed intra-text displacements bind shared tails and vectors.
# fix(symbol, addend, place) encodes a 32-bit relocation, absolute if place=0.
function fail(s) { bad=1; print "raw work: " s > "/dev/stderr"; exit 1 }
function hex(s,    n,i) {
    for(i=1;i<=length(s);i++) n=n*16+index("0123456789abcdef",substr(s,i,1))-1
    return n
}
function fix(sym,add,place,    v,i,out) {
    if (!(sym in addr)) fail("missing " sym)
    v=addr[sym]+add-place
    if(v < -2147483648 || v >= 2147483648) fail("relocation overflow")
    if(v<0) v+=4294967296
    for(i=0;i<4;i++) { out=out sprintf("%02x",v%256); v=int(v/256) }
    return out
}
function target(name,arity,    fk) {
    fk="fk_" arity "_" name
    if(type[name]!="T" || type[fk]!="T" || addr[name]!=addr[fk] || addr[name]<cursor) fail("target " name)
}
function ins(tag,bytes,sym,    name) {
    if(sym!="") {
        name=sym; sub(/^fk_[0-9]+_/,"",name)
        if(type[sym]!="T" || addr[sym]!=cursor || raw[name] != "pc=" length(tape) || mod[name]!=module) fail("export " sym)
        allowed[sym]=1; delete raw[name]
    }
    # The linker may insert alignment nops outside the raw event tape.
    # Include those as ordinary pure NOP sites so the byte map is total.
    if (plan!="") print sprintf("%x",cursor), (tag=="" ? "v" : "-"), (tag=="" ? "i" : tag), "-", 0, "@raw", length(tape), bytes > plan
    expected[cursor]=bytes; cursor+=length(bytes)/2; tape=tape tag
}
FILENAME!="-" {
    if($1=="machine") {
        if(machine++ || NF!=4 || $2!~/^module=[1-9][0-9]*$/) fail("machine")
        module=$2; hash=$3; effects=$4
    } else if($1=="raw") {
        if(!machine || NF!=4 || $2 in raw) fail("raw declaration")
        raw[$2]=$4; mod[$2]=$3
    } else if($1=="external") fail("external")
    next
}
$1=="TEXT" && mode=="binder" && !code {
    if(textEnd || NF!=3 || hex($2)!=4198400) fail("text layout")
    textEnd=4198400+hex($3); next
}
$0=="CODE" {
    cursor=first=addr["_start"]; allowed["_start"]=1
    if(type["_start"]!="T" || first!=hex(entry)) fail("entry")
    if(mode=="kernel") {
        if(addr["bootLong"]!=1048869 || addr["bootVectors"]!=1049120) fail("boot layout")
        kernel()
        target("kernelStart",1); target("kernelTrap",1)
    } else if(mode=="binder") {
        binder()
        if(cursor!=textEnd || addr["bindMain"]<4198400 || addr["bindMain"]>=first ||
           type["bindMain"]!="T" || type["fk_2_bindMain"]!="T" ||
           addr["bindMain"]!=addr["fk_2_bindMain"]) fail("binder layout")
    } else if(type["fk_3_tenantRead"]=="T" && addr["fk_3_tenantRead"]==first+26) {
        mode="tenant"
        tenant()
        target("tenantMain",2); target("tenantStop",3)
        if(addr["tenantStop"]!=cursor || module!="module=1") fail("tenant layout")
    } else {
        mode="fip"
        fip()
        target("fpMain",2); target("fpDispatch",2)
    }
    for(n in addr) if(type[n]=="T" && n~/^fk_/ && addr[n]==cursor) boundary++
    if(boundary!=(mode=="binder"?0:1)) fail("raw boundary")
    if(hash!="sha256=" digest || effects!="effects=" tape) fail("digest or effects")
    for(n in raw) fail("unknown raw " n)
    for(n in addr) if(addr[n]>=first && addr[n]<cursor && !(n in allowed) && type[n]!="t") fail("unexpected export " n)
    code=1; next
}
!code {
    if(NF!=3 || $1!~/^[0-9a-f]+$/ || $3 in addr) fail("symbol table")
    addr[$3]=hex($1); type[$3]=$2; next
}
$1~/^[0-9a-f]+:$/ {
    sub(/:$/,"",$1); a=hex($1)
    bytes=""; for(i=2;i<=NF && $i~/^[0-9a-f][0-9a-f]$/;i++) bytes=bytes $i
    if(!(a in expected) || "x" bytes != "x" expected[a]) fail("encoding at " $1)
    delete expected[a]
}
END {
    if(bad) exit 1
    if(!code) fail("missing code")
    for(a in expected) fail("missing instruction " a)
    print "Form: " mode ", " length(tape) " linked raw effects"
}
function kernel() {
    digest="f41a4e4485050ff67839232396d920287082ab42b916026d2d8eb7aff5344dcd"
    ins("K", "fa") # cli
    ins("i", "fc") # cld
    ins("d", "c705" fix("bootRoot",0,0) "" fix("bootLow",7,0) "") # movl $bootLow+7,bootRoot
    ins("d", "c705" fix("bootLow",0,0) "" fix("bootDir",7,0) "") # movl $bootDir+7,bootLow
    ins("d", "c705" fix("bootDir",0,0) "" fix("bootLeaves",3,0) "") # movl $bootLeaves+3,bootDir
    ins("d", "c705" fix("bootDir",8,0) "" fix("bootLeaves",4099,0) "") # movl $bootLeaves+4099,bootDir+8
    ins("d", "c705" fix("bootRoot",2048,0) "" fix("bootHigh",3,0) "") # movl $bootHigh+3,bootRoot+2048
    ins("d", "c705" fix("bootHigh",0,0) "" fix("bootMap",3,0) "") # movl $bootMap+3,bootHigh
    ins("d", "c705" fix("bootHigh",8,0) "" fix("bootMap",4099,0) "") # movl $bootMap+4099,bootHigh+8
    ins("d", "c705" fix("bootHigh",16,0) "" fix("bootMap",8195,0) "") # movl $bootMap+8195,bootHigh+16
    ins("d", "c705" fix("bootMap",0,0) "" fix("bootLeaves",3,0) "") # movl $bootLeaves+3,bootMap
    ins("d", "c705" fix("bootMap",4,0) "00000080") # movl $0x80000000,bootMap+4
    ins("d", "c705" fix("bootMap",8,0) "" fix("bootLeaves",4099,0) "") # movl $bootLeaves+4099,bootMap+8
    ins("d", "c705" fix("bootMap",12,0) "00000080") # movl $0x80000000,bootMap+12
    ins("i", "bf" fix("bootLeaves",0,0) "") # mov $bootLeaves,%edi
    ins("i", "31f6") # xor %esi,%esi
    ins("i", "b900040000") # mov $1024,%ecx
    ins("e", "8d4601") # lea 1(%esi),%eax
    ins("i", "ba00000080") # mov $0x80000000,%edx
    ins("i", "81fe00001000") # cmp $0x100000,%esi
    ins("q", "7217") # jb bootLeafStore
    ins("i", "81fe" fix("__fk_ro",0,0) "") # cmp $__fk_ro,%esi
    ins("q", "7304") # jae bootLeafData
    ins("i", "31d2") # xor %edx,%edx
    ins("j", "eb0b") # jmp bootLeafStore
    ins("i", "81fe" fix("__fk_rw",0,0) "") # cmp $__fk_rw,%esi
    ins("q", "7203") # jb bootLeafStore
    ins("i", "83c802") # or $2,%eax
    ins("d", "8907") # mov %eax,(%edi)
    ins("d", "895704") # mov %edx,4(%edi)
    ins("i", "81c600100000") # add $4096,%esi
    ins("i", "83c708") # add $8,%edi
    ins("q", "e2c9") # loop bootLeaf
    ins("i", "bf" fix("bootMap",16,0) "") # mov $bootMap+16,%edi
    ins("i", "b9fe050000") # mov $1534,%ecx
    ins("i", "b883004000") # mov $0x400083,%eax
    ins("d", "8907") # mov %eax,(%edi)
    ins("d", "c7470400000080") # movl $0x80000000,4(%edi)
    ins("i", "0500002000") # add $0x200000,%eax
    ins("i", "83c708") # add $8,%edi
    ins("q", "e2ed") # loop bootPages
    ins("i", "b830060000") # mov $0x630,%eax
    ins("K", "0f22e0") # mov %eax,%cr4
    ins("i", "b8" fix("bootRoot",0,0) "") # mov $bootRoot,%eax
    ins("K", "0f22d8") # mov %eax,%cr3
    ins("i", "b9800000c0") # mov $0xc0000080,%ecx
    ins("K", "0f32") # rdmsr
    ins("i", "0d01090000") # or $0x901,%eax
    ins("K", "0f30") # wrmsr
    ins("D", "0f0115" fix("bootGDT",56,0) "") # lgdt bootGDTR
    ins("K", "0f20c0") # mov %cr0,%eax
    ins("i", "83e0f3") # and $0xfffffff3,%eax
    ins("i", "0d23000180") # or $0x80010023,%eax
    ins("K", "0f22c0") # mov %eax,%cr0
    ins("J", "ea" fix("_start",281,0) "0800") # ljmp $8,$bootLong
    ins("i", "89db") # mov %ebx,%ebx
    ins("i", "b810000000") # mov $16,%eax
    ins("K", "8ed0") # mov %ax,%ss
    ins("K", "8ed8") # mov %ax,%ds
    ins("K", "8ec0") # mov %ax,%es
    ins("i", "31c0") # xor %eax,%eax
    ins("K", "8ee0") # mov %ax,%fs
    ins("K", "8ee8") # mov %ax,%gs
    ins("N", "bc" fix("bootStack",262144,0) "") # mov $bootStack+262144,%esp
    ins("K", "dbe3") # fninit
    ins("4", "0fae1425" fix("bootGDT",76,0) "") # ldmxcsr bootMX
    ins("h", "48892425" fix("bootTSS",4,0) "") # mov %rsp,bootTSS+4
    ins("b", "66c70425" fix("bootTSS",102,0) "6800") # movw $104,bootTSS+102
    ins("i", "b8" fix("bootTSS",0,0) "") # mov $bootTSS,%eax
    ins("b", "66890425" fix("bootGDT",42,0) "") # mov %ax,bootDesc+2
    ins("i", "c1e810") # shr $16,%eax
    ins("a", "880425" fix("bootGDT",44,0) "") # mov %al,bootDesc+4
    ins("i", "b828000000") # mov $40,%eax
    ins("K", "0f00d8") # ltr %ax
    ins("i", "bf" fix("bootTSS",112,0) "") # mov $bootIDT,%edi
    ins("i", "b8" fix("_start",532,0) "") # mov $bootVectors,%eax
    ins("i", "b921000000") # mov $33,%ecx
    ins("b", "668907") # mov %ax,(%rdi)
    ins("d", "c747020800008e") # movl $0x8e000008,2(%rdi)
    ins("i", "89c2") # mov %eax,%edx
    ins("i", "c1ea10") # shr $16,%edx
    ins("b", "66895706") # mov %dx,6(%rdi)
    ins("i", "83c010") # add $16,%eax
    ins("i", "83c710") # add $16,%edi
    ins("q", "e2e5") # loop bootGate
    ins("T", "0f011c25" fix("bootGDT",66,0) "") # lidt bootIDTR
    ins("i", "b9810000c0") # mov $0xc0000081,%ecx
    ins("i", "31c0") # xor %eax,%eax
    ins("i", "ba08001300") # mov $0x130008,%edx
    ins("K", "0f30") # wrmsr
    ins("i", "ffc1") # inc %ecx
    ins("i", "b8" fix("_start",1060,0) "") # mov $bootSys,%eax
    ins("i", "31d2") # xor %edx,%edx
    ins("K", "0f30") # wrmsr
    ins("i", "b9840000c0") # mov $0xc0000084,%ecx
    ins("i", "b8ffffffff") # mov $0xffffffff,%eax
    ins("K", "0f30") # wrmsr
    ins("i", "b011") # mov $17,%al
    ins("U", "e620") # out %al,$32
    ins("i", "b011") # mov $17,%al
    ins("U", "e6a0") # out %al,$160
    ins("i", "b020") # mov $32,%al
    ins("U", "e621") # out %al,$33
    ins("i", "b028") # mov $40,%al
    ins("U", "e6a1") # out %al,$161
    ins("i", "b004") # mov $4,%al
    ins("U", "e621") # out %al,$33
    ins("i", "b002") # mov $2,%al
    ins("U", "e6a1") # out %al,$161
    ins("i", "b001") # mov $1,%al
    ins("U", "e621") # out %al,$33
    ins("i", "b001") # mov $1,%al
    ins("U", "e6a1") # out %al,$161
    ins("i", "b0fe") # mov $254,%al
    ins("U", "e621") # out %al,$33
    ins("i", "b0ff") # mov $255,%al
    ins("U", "e6a1") # out %al,$161
    ins("i", "b034") # mov $52,%al
    ins("U", "e643") # out %al,$67
    ins("i", "b09c") # mov $156,%al
    ins("U", "e640") # out %al,$64
    ins("i", "b02e") # mov $46,%al
    ins("U", "e640") # out %al,$64
    ins("i", "4889df") # mov %rbx,%rdi
    ins("c", "e8" fix("kernelStart",-4,1049095) "") # call kernelStart
    ins("i", "bf7f000000") # mov $127,%edi
    ins("j", "e9c9030000") # jmp fk_1_kHalt
    ins("", "66662e0f1f840000000000") # alignment
    ins("p", "6a00") # pushq $0
    ins("p", "6a00") # pushq $0
    ins("j", "e929020000") # jmp bootTrap
    ins("", "0f1f8000000000") # alignment
    ins("p", "6a00") # pushq $0
    ins("p", "6a01") # pushq $1
    ins("j", "e919020000") # jmp bootTrap
    ins("", "0f1f8000000000") # alignment
    ins("p", "6a00") # pushq $0
    ins("p", "6a02") # pushq $2
    ins("j", "e909020000") # jmp bootTrap
    ins("", "0f1f8000000000") # alignment
    ins("p", "6a00") # pushq $0
    ins("p", "6a03") # pushq $3
    ins("j", "e9f9010000") # jmp bootTrap
    ins("", "0f1f8000000000") # alignment
    ins("p", "6a00") # pushq $0
    ins("p", "6a04") # pushq $4
    ins("j", "e9e9010000") # jmp bootTrap
    ins("", "0f1f8000000000") # alignment
    ins("p", "6a00") # pushq $0
    ins("p", "6a05") # pushq $5
    ins("j", "e9d9010000") # jmp bootTrap
    ins("", "0f1f8000000000") # alignment
    ins("p", "6a00") # pushq $0
    ins("p", "6a06") # pushq $6
    ins("j", "e9c9010000") # jmp bootTrap
    ins("", "0f1f8000000000") # alignment
    ins("p", "6a00") # pushq $0
    ins("p", "6a07") # pushq $7
    ins("j", "e9b9010000") # jmp bootTrap
    ins("", "0f1f8000000000") # alignment
    ins("p", "6a08") # pushq $8
    ins("j", "e9ab010000") # jmp bootTrap
    ins("", "660f1f840000000000") # alignment
    ins("p", "6a00") # pushq $0
    ins("p", "6a09") # pushq $9
    ins("j", "e999010000") # jmp bootTrap
    ins("", "0f1f8000000000") # alignment
    ins("p", "6a0a") # pushq $10
    ins("j", "e98b010000") # jmp bootTrap
    ins("", "660f1f840000000000") # alignment
    ins("p", "6a0b") # pushq $11
    ins("j", "e97b010000") # jmp bootTrap
    ins("", "660f1f840000000000") # alignment
    ins("p", "6a0c") # pushq $12
    ins("j", "e96b010000") # jmp bootTrap
    ins("", "660f1f840000000000") # alignment
    ins("p", "6a0d") # pushq $13
    ins("j", "e95b010000") # jmp bootTrap
    ins("", "660f1f840000000000") # alignment
    ins("p", "6a0e") # pushq $14
    ins("j", "e94b010000") # jmp bootTrap
    ins("", "660f1f840000000000") # alignment
    ins("p", "6a00") # pushq $0
    ins("p", "6a0f") # pushq $15
    ins("j", "e939010000") # jmp bootTrap
    ins("", "0f1f8000000000") # alignment
    ins("p", "6a00") # pushq $0
    ins("p", "6a10") # pushq $16
    ins("j", "e929010000") # jmp bootTrap
    ins("", "0f1f8000000000") # alignment
    ins("p", "6a11") # pushq $17
    ins("j", "e91b010000") # jmp bootTrap
    ins("", "660f1f840000000000") # alignment
    ins("p", "6a00") # pushq $0
    ins("p", "6a12") # pushq $18
    ins("j", "e909010000") # jmp bootTrap
    ins("", "0f1f8000000000") # alignment
    ins("p", "6a00") # pushq $0
    ins("p", "6a13") # pushq $19
    ins("j", "e9f9000000") # jmp bootTrap
    ins("", "0f1f8000000000") # alignment
    ins("p", "6a00") # pushq $0
    ins("p", "6a14") # pushq $20
    ins("j", "e9e9000000") # jmp bootTrap
    ins("", "0f1f8000000000") # alignment
    ins("p", "6a15") # pushq $21
    ins("j", "e9db000000") # jmp bootTrap
    ins("", "660f1f840000000000") # alignment
    ins("p", "6a00") # pushq $0
    ins("p", "6a16") # pushq $22
    ins("j", "e9c9000000") # jmp bootTrap
    ins("", "0f1f8000000000") # alignment
    ins("p", "6a00") # pushq $0
    ins("p", "6a17") # pushq $23
    ins("j", "e9b9000000") # jmp bootTrap
    ins("", "0f1f8000000000") # alignment
    ins("p", "6a00") # pushq $0
    ins("p", "6a18") # pushq $24
    ins("j", "e9a9000000") # jmp bootTrap
    ins("", "0f1f8000000000") # alignment
    ins("p", "6a00") # pushq $0
    ins("p", "6a19") # pushq $25
    ins("j", "e999000000") # jmp bootTrap
    ins("", "0f1f8000000000") # alignment
    ins("p", "6a00") # pushq $0
    ins("p", "6a1a") # pushq $26
    ins("j", "e989000000") # jmp bootTrap
    ins("", "0f1f8000000000") # alignment
    ins("p", "6a00") # pushq $0
    ins("p", "6a1b") # pushq $27
    ins("j", "eb7c") # jmp bootTrap
    ins("", "662e0f1f840000000000") # alignment
    ins("p", "6a00") # pushq $0
    ins("p", "6a1c") # pushq $28
    ins("j", "eb6c") # jmp bootTrap
    ins("", "662e0f1f840000000000") # alignment
    ins("p", "6a1d") # pushq $29
    ins("j", "eb5e") # jmp bootTrap
    ins("", "90") # alignment
    ins("", "66662e0f1f840000000000") # alignment
    ins("p", "6a1e") # pushq $30
    ins("j", "eb4e") # jmp bootTrap
    ins("", "90") # alignment
    ins("", "66662e0f1f840000000000") # alignment
    ins("p", "6a00") # pushq $0
    ins("p", "6a1f") # pushq $31
    ins("j", "eb3c") # jmp bootTrap
    ins("", "662e0f1f840000000000") # alignment
    ins("p", "6a00") # pushq $0
    ins("p", "6a20") # pushq $32
    ins("j", "eb2c") # jmp bootTrap
    ins("", "662e0f1f840000000000") # alignment
    ins("h", "48892425" fix("bootGDT",80,0) "") # mov %rsp,bootUserSP
    ins("N", "bc" fix("bootStack",262144,0) "") # mov $bootStack+262144,%esp
    ins("p", "6a1b") # pushq $27
    ins("P", "ff3425" fix("bootGDT",80,0) "") # pushq bootUserSP
    ins("p", "4153") # push %r11
    ins("p", "6a23") # pushq $35
    ins("p", "51") # push %rcx
    ins("p", "6a00") # pushq $0
    ins("p", "6800010000") # pushq $256
    ins("i", "fc") # cld
    ins("p", "50") # push %rax
    ins("p", "53") # push %rbx
    ins("p", "51") # push %rcx
    ins("p", "52") # push %rdx
    ins("p", "56") # push %rsi
    ins("p", "57") # push %rdi
    ins("p", "55") # push %rbp
    ins("p", "4150") # push %r8
    ins("p", "4151") # push %r9
    ins("p", "4152") # push %r10
    ins("p", "4153") # push %r11
    ins("p", "4154") # push %r12
    ins("p", "4155") # push %r13
    ins("p", "4156") # push %r14
    ins("p", "4157") # push %r15
    ins("r", "48837c247820") # cmpq $32,120(%rsp)
    ins("q", "751b") # jne bootDispatch
    ins("i", "b020") # mov $32,%al
    ins("U", "e620") # out %al,$32
    ins("r", "4883bc249000000008") # cmpq $8,144(%rsp)
    ins("q", "750c") # jne bootDispatch
    ins("m", "48ff05" fix("arena",28,1049732) "") # incq arena+32(%rip)
    ins("j", "e9ed000000") # jmp bootIret
    ins("r", "4c8b642478") # mov 120(%rsp),%r12
    ins("r", "48837c24700f") # cmpq $15,112(%rsp)
    ins("q", "7503") # jne bootSnapshot
    ins("i", "4531e4") # xor %r12d,%r12d
    ins("r", "4c8bac2488000000") # mov 136(%rsp),%r13
    ins("r", "4c8bb424a0000000") # mov 160(%rsp),%r14
    ins("r", "4c8bbc2498000000") # mov 152(%rsp),%r15
    ins("i", "4889e7") # mov %rsp,%rdi
    ins("c", "e8" fix("kernelTrap",-4,1049785) "") # call kernelTrap
    ins("r", "4883bc249000000023") # cmpq $35,144(%rsp)
    ins("q", "0f853ffdffff") # jne bootFatal
    ins("i", "4889e7") # mov %rsp,%rdi
    ins("j", "eb03") # jmp bootValidate
    ins("i", "4531e4", "fk_1_kEnter") # xor %r12d,%r12d
    ins("N", "4889fc") # mov %rdi,%rsp
    ins("r", "488b842488000000") # mov 136(%rsp),%rax
    ins("r", "480b8424a0000000") # or 160(%rsp),%rax
    ins("i", "48c1e82f") # shr $47,%rax
    ins("q", "0f851afdffff") # jnz bootFatal
    ins("w", "48c784249000000023000000") # movq $35,144(%rsp)
    ins("w", "48c78424a80000001b000000") # movq $27,168(%rsp)
    ins("r", "488b942498000000") # mov 152(%rsp),%rdx
    ins("u", "4881a42498000000d50d2500") # andq $0x250dd5,152(%rsp)
    ins("u", "48818c249800000002020000") # orq $0x202,152(%rsp)
    ins("i", "4981fc00010000") # cmp $256,%r12
    ins("q", "7548") # jne bootIret
    ins("r", "48817c247800010000") # cmpq $256,120(%rsp)
    ins("q", "753d") # jne bootIret
    ins("r", "4c3bac2488000000") # cmp 136(%rsp),%r13
    ins("q", "7533") # jne bootIret
    ins("r", "4c3b6c2460") # cmp 96(%rsp),%r13
    ins("q", "752c") # jne bootIret
    ins("r", "4c3bb424a0000000") # cmp 160(%rsp),%r14
    ins("q", "7522") # jne bootIret
    ins("i", "4939d7") # cmp %rdx,%r15
    ins("q", "751d") # jne bootIret
    ins("r", "4c3bbc2498000000") # cmp 152(%rsp),%r15
    ins("q", "7513") # jne bootIret
    ins("r", "4c3b7c2420") # cmp 32(%rsp),%r15
    ins("q", "750c") # jne bootIret
    ins("i", "49f7c728f5ffff") # test $~0xad7,%r15
    ins("q", "7503") # jnz bootIret
    ins("i", "f9") # stc
    ins("j", "eb01") # jmp bootPop
    ins("i", "f8") # clc
    ins("o", "415f") # pop %r15
    ins("o", "415e") # pop %r14
    ins("o", "415d") # pop %r13
    ins("o", "415c") # pop %r12
    ins("o", "415b") # pop %r11
    ins("o", "415a") # pop %r10
    ins("o", "4159") # pop %r9
    ins("o", "4158") # pop %r8
    ins("o", "5d") # pop %rbp
    ins("o", "5f") # pop %rdi
    ins("o", "5e") # pop %rsi
    ins("o", "5a") # pop %rdx
    ins("o", "59") # pop %rcx
    ins("o", "5b") # pop %rbx
    ins("o", "58") # pop %rax
    ins("q", "7308") # jnc bootSlowReturn
    ins("W", "488b642428") # mov 160-120(%rsp),%rsp
    ins("X", "480f07") # sysretq
    ins("S", "4883c410") # add $16,%rsp
    ins("L", "48cf") # iretq
    ins("i", "4889d1", "fk_3_kCopy") # mov %rdx,%rcx
    ins("M", "f3a4") # rep movsb
    ins("t", "c3") # ret
    ins("i", "4889d1", "fk_3_kFill") # mov %rdx,%rcx
    ins("i", "89f0") # mov %esi,%eax
    ins("B", "f3aa") # rep stosb
    ins("t", "c3") # ret
    ins("i", "b003", "fk_1_putByte") # mov $3,%al
    ins("U", "e6e9") # out %al,$0xe9
    ins("i", "b001") # mov $1,%al
    ins("U", "e6e9") # out %al,$0xe9
    ins("i", "31c0") # xor %eax,%eax
    ins("U", "e6e9") # out %al,$0xe9
    ins("i", "89f8") # mov %edi,%eax
    ins("U", "e6e9") # out %al,$0xe9
    ins("t", "c3") # ret
    ins("i", "89f8", "fk_1_burstBytes") # mov %edi,%eax
    ins("V", "e7e8") # out %eax,$0xe8
    ins("t", "c3") # ret
    ins("i", "89f8", "fk_3_debugBytes") # mov %edi,%eax
    ins("U", "e6e9") # out %al,$0xe9
    ins("i", "89d1") # mov %edx,%ecx
    ins("i", "89d0") # mov %edx,%eax
    ins("U", "e6e9") # out %al,$0xe9
    ins("i", "c1e808") # shr $8,%eax
    ins("U", "e6e9") # out %al,$0xe9
    ins("i", "bae9000000") # mov $0xe9,%edx
    ins("i", "fc") # cld
    ins("O", "f36e") # rep outsb
    ins("t", "c3") # ret
    ins("K", "fa", "fk_1_kHalt") # cli
    ins("i", "b004") # mov $4,%al
    ins("U", "e6e9") # out %al,$0xe9
    ins("i", "b001") # mov $1,%al
    ins("U", "e6e9") # out %al,$0xe9
    ins("i", "31c0") # xor %eax,%eax
    ins("U", "e6e9") # out %al,$0xe9
    ins("i", "89f8") # mov %edi,%eax
    ins("U", "e6e9") # out %al,$0xe9
    ins("i", "400fb6c7") # movzbl %dil,%eax
    ins("i", "ba7e000000") # mov $126,%edx
    ins("i", "39d0") # cmp %edx,%eax
    ins("i", "0f47c2") # cmova %edx,%eax
    ins("i", "ffc0") # inc %eax
    ins("V", "e7f4") # out %eax,$0xf4
    ins("H", "f4") # hlt
    ins("j", "ebfd") # jmp bootStop
    ins("K", "fb", "fk_0_kIdle") # sti
    ins("H", "f4") # hlt
    ins("K", "fa") # cli
    ins("t", "c3") # ret
    ins("i", "b9010100c0", "fk_1_kSetGS") # mov $0xc0000101,%ecx
    ins("j", "eb0e") # jmp kSetBase
    ins("i", "b9010100c0", "fk_0_kGetGS") # mov $0xc0000101,%ecx
    ins("K", "0f32") # rdmsr
    ins("j", "eb1c") # jmp bootJoin
    ins("i", "b9000100c0", "fk_1_kSetFS") # mov $0xc0000100,%ecx
    ins("i", "89f8") # mov %edi,%eax
    ins("i", "4889fa") # mov %rdi,%rdx
    ins("i", "48c1ea20") # shr $32,%rdx
    ins("K", "0f30") # wrmsr
    ins("t", "c3") # ret
    ins("i", "b9000100c0", "fk_0_kGetFS") # mov $0xc0000100,%ecx
    ins("K", "0f32") # rdmsr
    ins("j", "eb02") # jmp bootJoin
    ins("K", "0f31", "fk_0_kClock") # rdtsc
    ins("i", "48c1e220") # shl $32,%rdx
    ins("i", "4809d0") # or %rdx,%rax
    ins("t", "c3") # ret
    ins("K", "0f20d0", "fk_0_readFault") # mov %cr2,%rax
    ins("t", "c3") # ret
    ins("K", "0f20d8", "fk_0_kRoot") # mov %cr3,%rax
    ins("t", "c3") # ret
    ins("K", "0f013f", "fk_1_kInvalidate") # invlpg (%rdi)
    ins("t", "c3") # ret
    ins("i", "4889f1", "fk_3_kPrefix") # mov %rsi,%rcx
    ins("i", "4889d0") # mov %rdx,%rax
    ins("R", "f348af") # repe scasq
    ins("q", "7403") # je kPrefixDone
    ins("i", "48ffc1") # inc %rcx
    ins("i", "4889f0") # mov %rsi,%rax
    ins("i", "4829c8") # sub %rcx,%rax
    ins("t", "c3") # ret
    ins("i", "4889d1", "fk_3_kSetWords") # mov %rdx,%rcx
    ins("i", "4889f0") # mov %rsi,%rax
    ins("Q", "f348ab") # rep stosq
    ins("t", "c3") # ret
    ins("K", "0f22df", "fk_1_kSwitch") # mov %rdi,%cr3
    ins("t", "c3") # ret
    ins("F", "480fae07", "fk_1_kSaveFP") # fxsave64 (%rdi)
    ins("t", "c3") # ret
    ins("G", "480fae0f", "fk_1_kLoadFP") # fxrstor64 (%rdi)
    ins("t", "c3") # ret
    ins("i", "4885f6", "fk_2_getEntropy") # test %rsi,%rsi
    ins("q", "7438") # jz entropyOK
    ins("p", "53") # push %rbx
    ins("i", "b801000000") # mov $1,%eax
    ins("K", "0fa2") # cpuid
    ins("o", "5b") # pop %rbx
    ins("i", "f7c100000040") # test $0x40000000,%ecx
    ins("q", "740d") # jz entropyBad
    ins("i", "b90a000000") # mov $10,%ecx
    ins("K", "480fc7f0") # rdrand %rax
    ins("q", "7205") # jc entropyHave
    ins("q", "e2f8") # loop entropyTry
    ins("i", "31c0") # xor %eax,%eax
    ins("t", "c3") # ret
    ins("i", "b908000000") # mov $8,%ecx
    ins("a", "8807") # mov %al,(%rdi)
    ins("i", "48ffc7") # inc %rdi
    ins("i", "48ffce") # dec %rsi
    ins("q", "7408") # jz entropyOK
    ins("i", "48c1e808") # shr $8,%rax
    ins("q", "e2f0") # loop entropyByte
    ins("j", "ebd9") # jmp entropyWord
    ins("i", "b801000000") # mov $1,%eax
    ins("t", "c3") # ret
    ins("i", "89f8", "fk_1_wallRead") # mov %edi,%eax
    ins("U", "e670") # outb %al,$0x70
    ins("I", "e471") # inb $0x71,%al
    ins("t", "c3") # ret
    ins("i", "b800000000", "fk_0_kbdStatus") # mov $0,%eax
    ins("I", "e464") # inb $0x64,%al
    ins("t", "c3") # ret
    ins("i", "b800000000", "fk_0_kbdData") # mov $0,%eax
    ins("I", "e460") # inb $0x60,%al
    ins("t", "c3") # ret
}
function fip() {
    digest="94a0bebb514ab3e1b2ef9fa306faf99e43cfe0df6b6df98d337c85c9cc6d4f7f"
    ins("r", "488b3c24") # mov 0(%rsp),%rdi
    ins("e", "488d742408") # lea 8(%rsp),%rsi
    ins("c", "e8" fix("fk_2_fpMain",-4,4198410) "") # call fk_2_fpMain
    ins("i", "4889c7") # mov %rax,%rdi
    ins("i", "b83c000000") # mov $60,%eax
    ins("x", "0f05") # syscall
    ins("Z", "0f0b") # ud2
    ins("i", "4989e3", "fk_3_fpOnStack") # mov %rsp,%r11
    ins("N", "4889fc") # mov %rdi,%rsp
    ins("p", "4153") # push %r11
    ins("S", "4883ec08") # sub $8,%rsp
    ins("i", "4889f7") # mov %rsi,%rdi
    ins("i", "4889d6") # mov %rdx,%rsi
    ins("c", "e8" fix("fk_2_fpDispatch",-4,4198445) "") # call fk_2_fpDispatch
    ins("W", "488b642408") # mov 8(%rsp),%rsp
    ins("t", "c3") # ret
    ins("i", "4889f2", "fk_2_fpRawRead") # mov %rsi,%rdx
    ins("i", "4889fe") # mov %rdi,%rsi
    ins("i", "31ff") # xor %edi,%edi
    ins("i", "31c0") # xor %eax,%eax
    ins("x", "0f05") # syscall
    ins("t", "c3") # ret
    ins("i", "4889f2", "fk_2_fpRawWrite") # mov %rsi,%rdx
    ins("i", "4889fe") # mov %rdi,%rsi
    ins("i", "bf01000000") # mov $1,%edi
    ins("i", "b801000000") # mov $1,%eax
    ins("x", "0f05") # syscall
    ins("t", "c3") # ret
}
function tenant() {
    digest="fdaf89dd8eb57570cabe8a1d1c592370a835c7507d5c654e56010a557135a9e8"
    ins("r", "488b3c24")
    ins("e", "488d742408")
    ins("c", "e8" fix("fk_2_tenantMain",0,cursor+5))
    ins("i", "4889c7")
    ins("i", "b83c000000") # exit
    ins("x", "0f05")
    ins("Z", "0f0b")
    ins("i", "31c0", "fk_3_tenantRead")
    ins("x", "0f05")
    ins("t", "c3")
    ins("i", "b801000000", "fk_3_tenantWrite")
    ins("x", "0f05")
    ins("t", "c3")
    ins("i", "b803000000", "fk_1_tenantClose")
    ins("x", "0f05")
    ins("t", "c3")
    ins("i", "31ff", "fk_0_tenantIdle")
    ins("i", "31f6")
    ins("i", "ba01000000")
    ins("i", "b807000000") # poll
    ins("x", "0f05")
    ins("t", "c3")
}
function binder() {
    digest="c52141f9446aee1cd0407c452580c34190c90b68231593bf8f3bd02ec104bb79"
    ins("r", "488b3c24") # mov (%rsp),%rdi
    ins("e", "488d742408") # lea 8(%rsp),%rsi
    ins("c", "e8" fix("fk_2_bindMain",0,cursor+5))
    ins("i", "4889c7") # mov %rax,%rdi
    ins("i", "b83c000000") # exit
    ins("x", "0f05")
    ins("Z", "0f0b")
    ins("i", "4889f8", "fk_4_bindIO")
    ins("i", "4889f7")
    ins("i", "4889d6")
    ins("i", "4889ca")
    ins("i", "4531d2") # xor %r10d,%r10d
    ins("x", "0f05")
    ins("t", "c3")
}
