# Build one dense SiImage. Input: ELF section metadata, plans from both
# independent linked checkers, BYTES, followed by od -An -v -tx1.
# Addresses in the four layouts fit in 32 bits. Never convert word
# operands to AWK numbers, even just to compare them for equality.
function fail(reason) {
    print "check-model: " reason " at line " NR > "/dev/stderr"
    bad=1; exit 1
}
function addr(s,   p,i) {
    if (s !~ /^[0-9a-f]+$/) fail("malformed address")
    sub(/^0+/,"",s); if (length(s)>8) fail("address out of range")
    for (i=1; i<=length(s); ++i) p=p*16+index(hex,substr(s,i,1))-1
    return p+0
}
function value(s,   d,i,y,c) {
    if (s=="-") return "0"
    if (s !~ /^-?[0-9a-f]+$/) fail("bad operand")
    c=sub(/^-/ ,"",s)
    if (length(s)>16) fail("oversized operand")
    if (c) {
        for (i=length(s); i>length(s)-16; --i) {
            d=15+c-(i>0 ? index(hex,substr(s,i,1))-1 : 0)
            y=substr(hex,(d%16)+1,1) y
            c=int(d/16)
        }
        s=y
    }
    sub(/^0+/,"",s); return length(s) ? s : "0"
}
BEGIN {hex="0123456789abcdef"}
NR==1 {
    if ($1!="TEXT" || NF!=6 || length($5)!=64 || length($6)!=64 ||
        $5 !~ /^[0-9a-f]+$/ || $6 !~ /^[0-9a-f]+$/) fail("invalid metadata")
    base=addr($2); end=base+addr($3); entry=addr($4); elf=$5; ledger=$6
    # The boot magic, flags and checksum have their own mandatory check.
    if (base==1048576 && entry==base+12) skip=12
    else if (layout=="PrivateProbe" && base==4210688 && entry==base && end==base+3650) skip=0
    else if (base!=4198400) fail("unknown text layout")
    pc=base; first=base+skip; next
}
$1=="BYTES" && !bytes && NF==1 {bytes=1; next}
!bytes {
    a=addr($1)
    if (a<first || a>=end || (a in op)) fail("unexpected or duplicate instruction address")
    if (NF==8 && $6=="@raw") {
        if ($2!="-" && ($2!="v" || $3!="i")) fail("invalid raw instruction")
        if ($8 !~ /^[0-9a-f]+$/ || length($8)%2 || $4!="-" || $5!="0") fail("bad raw entry")
        raw[a]=$8
    } else if (NF!=7 || $2 !~ /^[A-Za-z0-4]$/ || $6 !~ /^[A-Za-z_][A-Za-z_0-9]*$/) fail("bad ordinary entry")
    if ($3 !~ /^[a-zA-Z0-9]$/ || $5 !~ /^[0-9]+$/ || $7 !~ /^[0-9]+$/) fail("bad fields")
    op[a]=$2; effect[a]=$3; operand[a]=$4; frame[a]=$5; src[a]=$6; row[a]=$7; count++
    next
}
{
    for (i=1; i<=NF; ++i) {
        if ($i !~ /^[0-9a-f][0-9a-f]$/ || pc>=end) fail("invalid text")
        if (pc>=first) {
            if (pc in op) {num[pc]=n+0; ip[n++]=here=pc}
            if (!here || pc-here>=15) fail("unmapped text byte")
            chunk[here]=chunk[here] $i
        }
        pc++
    }
}
END {
    if (bad) exit 1
    if (!bytes || pc!=end || !n || n!=count || !(entry in num)) fail("incomplete text or no entry point")
    print "form-model",1,elf,ledger
    print "text",sprintf("%x",first),end-first,num[entry],n
    for (i=0; i<n; ++i) {
        a=ip[i]
        if ((a in raw) && "@" raw[a]!="@" chunk[a]) fail("raw bytes disagree")
        if (op[a] ~ /^[CH-N]$/) {
            target=addr(operand[a]); if (!(target in num)) fail("non-instruction target")
            x=sprintf("%x",num[target])
        } else x=value(operand[a])
        print "site",i,sprintf("%x",a),op[a],effect[a],x,frame[a],chunk[a],src[a],row[a]
    }
}
