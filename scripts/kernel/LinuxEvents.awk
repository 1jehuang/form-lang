# Trusted GNU objdump adapter. Keep bytes, operands, addresses and symbol
# annotations in the attested stream. No reachability pruning of raw stubs.
function reject() { print "LinuxEvents: rejected " name ": " $0 > "/dev/stderr"; bad=1; exit 1 }
function hex(s,    i,n) {
    sub(/^0x/,"",s)
    if (s !~ /^[0-9a-f]+$/) reject()
    for(i=1;i<=length(s);i++) n=n*16+index("0123456789abcdef",substr(s,i,1))-1
    return n
}
function classify(op,a,    b,src,dst,slot) {
    if(op~/^(call|jmp|ja|jae|jb|jbe|je|jne)$/) {
        edge[hex(a)]=1
        return op=="call"?"c":(op=="jmp"?"j":"q")
    }
    if(op=="lea") return "e"
    if(op=="rep" && a=="movsb") return "M"
    if(op=="pushf") return "f"
    if(op=="popf") return "g"
    if(op=="push" && a~/^[$%]/) return "p"
    if(op=="pop" && a~/^%r/) return "o"
    if(op=="leave") return "l"
    if(op=="ret") return "t"
    if(op=="syscall") return "x"
    if(op=="ud2") return "Z"
    if(op=="cld") return "i"
    if(op~/^(rdtsc|lfence)$/) return "K"
    if(op=="incq" && a~/\(%rip\)$/) return "m"
    if(split(a,b,",")>2) reject()
    src=b[1]; dst=b[2]; slot=(a~/\(%r(bp|sp)\)/)
    if(op=="movdqu" && a=="(%rdi),%xmm0") return "y"
    if(op=="movdqu" && a=="%xmm0,(%rsp)") return "z"
    if(op=="movb" && dst~/\(%rsp\)$/) return "n"
    if(op~/^(andq|or)$/ && dst=="(%rsp)") return "u"
    if(op=="cmpq" && dst~/\(%rip\)$/) return "8"
    if(src~/\)$/) {
        if(op=="movzbq") return "1"
        if(op=="movzwq") return "2"
        if(op=="mov" && dst=="%eax") return "4"
        if(op~/^(mov|cmp)$/ && dst~/^%r([abcd]x|[sb]p|[sd]i|[89]|1[0-5])$/) return slot?"r":"8"
        reject()
    }
    if(dst~/\)$/ && op=="mov") {
        if(src=="%cl") return "a"
        if(src=="%cx") return "b"
        if(src=="%ecx") return "d"
        if(src~/^%r([abcd]x|[sb]p|[sd]i|[89]|1[0-5])$/) return slot?"w":"h"
        reject()
    }
    if(src!~/^[$%]/ || (dst!="" && dst!~/^%/)) reject()
    if(dst=="%rsp" && op=="sub") return "s"
    if(dst=="%rsp" && op=="add") return "S"
    if(op=="div") return "v"
    if(op~/^(mov|movabs|movq|add|sub|cmp|and|or|xor|imul|shl|shr|test|cmovb|pxor|cvtsi2sd|cvttsd2si)$/) return "i"
    reject()
}
quote { consume($1); next }
/start address/ { entry=hex($3) }
$2==".text" { pc=hex($4); end=pc+hex($3) }
/^Disassembly of section / { if($4!=".text:" || text++) reject(); next }
!text || !NF || /^[0-9a-f]+ <.*>:$/ { next }
{
    split($0,line,"\t"); addr=$1; sub(/:$/,"",addr)
    if(hex(addr)!=pc) reject()
    n=split(line[2],bytes," "); if(!n || n>15) reject()
    for(i=1;i<=n;i++) if(bytes[i]!~/^[0-9a-f][0-9a-f]$/) reject()
    # PrivateProbe.s ends with .balign 16384,0 and .byte 0 after RET.
    if(name=="PrivateProbe" && pc>=hex("404e42")) {
        if(last!="t" || line[2]~/[^0 ]/) reject()
        print "padding",$0
    } else {
        split(line[3],fields," "); last=classify(fields[1],fields[2])
        start[pc]=1; print last,$0
    }
    pc+=n
}
END {
    if(quote) { if(bad || chunk!="") exit 1; for(key in uses) print "traffic_" key,uses[key] > manifest; exit }
    if(bad || !text || pc!=end || !(entry in start) || last!="t") reject()
    for(target in edge) if(!(target in start)) reject()
}

# Keep REP counts independent and host flags, XMM and byte slots singleton.
BEGIN {
    if(quote) {
        split("zero one two three four five six seven",small)
        store["a"]=1; store["b"]=2; store["d"]=4; store["h"]=store["m"]=8
        print "import EffectTape"
    }
}
function nat(v) {
    if(v<8) return small[v+1]
    return "(add " nat(v%8) " (mul (succ seven) " nat(int(v/8)) "))"
}
function consume(tag) {
    if(tag=="padding") return
    if(tag=="end" || tag=="M" || tag~/^[fgyzn]$/) {
        emit(chunk); chunk=""
        if(tag!="end") emit(tag)
    } else {
        chunk=chunk tag
        if(length(chunk)==3) { emit(chunk); chunk="" }
    }
}
function emit(t,    n,i,x,r,w,p,s,c,d,literal,k,rd,wr) {
    if(t=="" || uses[t]++) return
    literal="etNil"; n=length(t)
    for(i=n;i;i--) {
        x=substr(t,i,1); literal="(etCons me_" x " " literal ")"
        if(x~/[1248]/) r+=x
        if(x=="y") r+=16
        if(x=="z") s+=16
        if(x=="n") s++
        if(x=="m") r+=8
        w+=store[x]
        if(x~/[rtloug]/) p+=8
        if(x~/[wcpuf]/) s+=8
        if(x~/[ctjqx]/) c++
        if(x~/[xZKfg]/) d++
    }
    k=(t=="M"?"k":"zero"); rd=nat(r+p); wr=nat(w+s)
    if(t=="M") rd=wr="(add zero k)"
    print "def tape_" t " : EtTape := " literal
    print "theorem traffic_" t (k=="k"?" (k : Nat)":"") " : etCheck tape_" t,k,nat(n),rd,wr,nat(p),nat(s),"zero zero",nat(c),nat(d),":= etRefl tape_" t,k
}
