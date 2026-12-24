# Independent byte check for Model.awk v1. Only bounded counters, addresses
# and signed displacements enter arithmetic. Prefix comparisons to force
# string equality even for numeric-looking hex (including exponent notation).
function fail(msg) {
    print "operands: " msg " at line " NR > "/dev/stderr"
    bad=1; exit 1
}
function nat(s) {
    if (s !~ /^(0|[1-9][0-9]*)$/ || length(s)>10 || s+0>4294967295) fail("bad counter")
    return s+0
}
function uint(s,    i,n) {
    if (length(s)>8 || s !~ /^[0-9a-f]+$/) fail("expected u32 hex")
    for (i=1;i<=length(s);i++) n=n*16+index(hex,substr(s,i,1))-1
    return n+0
}
function consume(prefix,    n) {
    n=length(prefix)
    if (!n || ":" substr(bytes,1,n)!=":" prefix) return 0
    bytes=substr(bytes,n+1); return 1
}
function little(n,    s,i) {
    if (length(bytes)!=2*n) fail("wrong operand width")
    for (i=1;i<=2*n;i+=2) s=substr(bytes,i,2) s
    bytes=""; return s
}
function signed(n,    u,mod) {
    u=uint(little(n)); mod=(n==1 ? 256 : 4294967296)
    return u>=mod/2 ? u-mod : u
}
function word(n) {
    if (n<0) return "ffffffff" sprintf("%08x",4294967296+n)
    return sprintf("%x",n)
}
function expect(s) {
    sub(/^0+/,"",s); if (!length(s)) s="0"
    if (length(bytes) || ":" s!=":" $6) fail("opcode or operand mismatch for " $4)
}
# ModRM with mod=00,01,10. RBP slots always require a displacement.
function displacement(base,slot) {
    if (!slot && consume(sprintf("%02x",base))) return 0
    if (consume(sprintf("%02x",base+64))) return signed(1)
    if (consume(sprintf("%02x",base+128))) return signed(4)
    fail("wrong addressing mode")
}
function decode(op,frame,    i,d,store,reg) {
    if (op in fixed) {
        if (!consume(fixed[op])) fail("wrong fixed instruction")
        expect("0")
    } else if (op in near) {
        if (consume(near[op])) d=signed(4)
        else if (consume(shortform[op])) d=signed(1)
        else fail("wrong control transfer")
        dest[count]=uint($6); target[count]=after+d
    } else if (op=="P") {
        if (!consume("488d05")) fail("expected RIP-relative lea")
        expect(word(after+signed(4)))
    } else if (op=="z") {
        if (consume("4883ec")) d=signed(1)
        else if (consume("4881ec")) d=signed(4)
        else fail("wrong frame allocation")
        if (d!=frame) fail("frame mismatch")
        expect(word(d))
    } else if ((i=index("TWZcfil",op))) {
        if (consume(rex[i] "c7" sprintf("%02x",192+code[i]))) expect(word(signed(4)))
        else if (consume(rex[i] sprintf("%02x",184+code[i]))) expect(little(8))
        else fail("wrong immediate move")
    } else if ((i=index("SVYbehk",op)) || (i=index("UXadgjm",op))) {
        store=index("UXadgjm",op)
        reg=(rex[i]=="49" ? "4c" : "48")
        if (!consume(reg (store ? "89" : "8b"))) fail("wrong slot move")
        d=-displacement(5+8*code[i],1)
        if (d<8 || d%8 || d>frame || (store && i<7 && d!=8*i)) fail("invalid slot")
        expect(word(d))
    } else if ((i=index("nopqrstu",op))) {
        if (!consume(mem[i])) fail("wrong memory operation")
        expect(word(displacement(i<=4 ? 0 : 8,0)))
    } else fail("unknown operation")
}
BEGIN {
    hex="0123456789abcdef"
    split("4801c8 4821c8 4839c8 480f42c2 48f7f1 480fafc1 c9 4889e5 4889d0 90 4809c8 55 c3 4829c8 48d3e0 48d3e8 4831c8 31d2",a)
    for (i in a) fixed[substr("ABDEFGOQRvwxy01234",i,1)]=a[i]
    near["C"]="e8"; near["H"]="e9"; shortform["H"]="eb"
    for (i=1;i<=6;i++) {
        op=substr("IJKLMN",i,1); cc=substr("452763",i,1)
        near[op]="0f8" cc; shortform[op]="7" cc
    }
    split("48 48 48 48 49 49 48",rex); split("7 6 2 1 0 1 0",code)
    split("480fb6 480fb7 8b 488b 88 6689 89 4889",mem)
    count=0
}
NR==1 {
    if (NF!=4 || $1!="form-model" || ":" $2!=":1" || length($3)!=64 || length($4)!=64 || ($3 $4) !~ /^[0-9a-f]+$/) fail("bad header")
    next
}
NR==2 {
    if (NF!=5 || $1!="text") fail("bad layout")
    pc=uint($2); limit=pc+nat($3); total=nat($5)
    if (limit>4294967296 || nat($4)>=total) fail("invalid layout")
    next
}
{
    if (NF!=10 || $1!="site" || nat($2)!=count || uint($3)!=pc || $5 !~ /^[A-Za-z0-9]$/ ||
        $6 !~ /^(0|[1-9a-f][0-9a-f]*)$/ || length($6)>16 || $8 !~ /^[0-9a-f]+$/ || length($8)%2 || length($8)>30) fail("bad site")
    frame=nat($7); nat($10); bytes=$8; after=pc+length(bytes)/2
    if ($9=="@raw") {
        if (($4!="-" && $4!="v") || frame || ":" $6!=":0") fail("bad raw shape")
    } else {
        if ($9 !~ /^[A-Za-z_][A-Za-z_0-9]*$/ || $4 !~ /^[A-Za-z0-4]$/) fail("bad ordinary shape")
        if (($9 in frames) && frames[$9]!=frame) fail("inconsistent frame")
        frames[$9]=frame; decode($4,frame); ordinary++
    }
    ip[count++]=pc; pc=after
}
END {
    if (bad) exit 1
    if (NR<3 || count!=total || pc!=limit) fail("incomplete text")
    for (i in dest) if (!(dest[i] in ip) || ip[dest[i]]!=target[i]) fail("wrong target at site " i)
    print "operands: checked",ordinary+0,"ordinary sites of",count
}
