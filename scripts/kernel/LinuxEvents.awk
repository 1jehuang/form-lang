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
    if(op~/^(rdtsc|lfence|cld)$/) return "K"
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

# Quote ordered chunks once, keeping independent symbolic REP counts. The
# Linux-only singleton rows use MachineEvent's MeRow directly: f/g push/pop
# flags, y/z unaligned vector load/stack store, n byte stack store.
BEGIN {
    if(quote) {
        split("zero one two three four five six seven",small)
        store["a"]=1; store["b"]=2; store["d"]=4; store["h"]=store["m"]=8
        print "import EffectTape"
        print "def linuxProject (row : MeRow) (P : EtPredicate) : Prop :="
        print "  P one (row (fun (a b r w i o j z d u : Nat) => add a r)) (row (fun (a b r w i o j z d u : Nat) => add b w)) (row (fun (a b r w i o j z d u : Nat) => r)) (row (fun (a b r w i o j z d u : Nat) => w)) (row (fun (a b r w i o j z d u : Nat) => i)) (row (fun (a b r w i o j z d u : Nat) => o)) (row (fun (a b r w i o j z d u : Nat) => j)) (row (fun (a b r w i o j z d u : Nat) => z))"
        print "def linuxCheck (row : MeRow) (rd wr pop push world : Nat) : Prop := forall (P : EtPredicate), linuxProject row P -> P one rd wr pop push zero zero zero world"
        row["f"]="zero zero zero meWord zero zero zero one meWord zero"
        row["g"]="zero zero meWord zero zero zero zero one zero meWord"
        row["y"]="(add meWord meWord) zero zero zero zero zero zero zero zero zero"
        row["z"]="zero zero zero (add meWord meWord) zero zero zero zero zero zero"
        row["n"]="zero zero zero one zero zero zero zero zero zero"
    }
}
function nat(v) {
    if(v<8) return small[v+1]
    return "(add " nat(v%8) " (mul (succ seven) " nat(int(v/8)) "))"
}
function consume(tag) {
    if(tag=="padding") return
    if(tag=="end" || tag=="M" || tag in row) {
        emit(chunk); chunk=""
        if(tag!="end") emit(tag)
    } else {
        chunk=chunk tag
        if(length(chunk)==3) { emit(chunk); chunk="" }
    }
}
function emit(t,    n,i,x,r,w,p,s,c,d,literal,k,rd,wr) {
    if(t=="" || uses[t]++) return
    if(t in row) {
        p=(t=="g"?8:0); s=(t=="f"?8:(t=="n"?1:(t=="z"?16:0)))
        print "def linux_" t " : MeRow := meRow " row[t]
        print "theorem traffic_" t " : linuxCheck linux_" t,nat(t=="y"?16:p),nat(s),nat(p),nat(s),nat(t~/[fg]/),":= fun (P : EtPredicate) (h : linuxProject linux_" t " P) => h"
        return
    }
    literal="etNil"; n=length(t)
    for(i=n;i;i--) {
        x=substr(t,i,1); literal="(etCons me_" x " " literal ")"
        if(x~/[1248]/) r+=x
        if(x=="m") r+=8
        w+=store[x]
        if(x~/[rtlou]/) p+=8
        if(x~/[wcpu]/) s+=8
        if(x~/[ctjqx]/) c++
        if(x~/[xZK]/) d++
    }
    k=(t=="M"?"k":"zero"); rd=nat(r+p); wr=nat(w+s)
    if(t=="M") rd=wr="(add zero k)"
    print "def tape_" t " : EtTape := " literal
    print "theorem traffic_" t (k=="k"?" (k : Nat)":"") " : etCheck tape_" t,k,nat(n),rd,wr,nat(p),nat(s),"zero zero",nat(c),nat(d),":= etRefl tape_" t,k
}
