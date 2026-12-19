# Pass original token strings, never numerically coerced fields. LC_ALL=C.
function number64(token,    s,i,j,carry,v,limb,out) {
    if (token ~ /^0x[0-9a-fA-F]+$/) {
        s = substr(token,3)
        sub(/^0+/, "", s)
        if (length(s) > 16) reject("uint64 overflow: " token)
        return "h" substr("0000000000000000",1,16-length(s)) tolower(s)
    }
    if (token !~ /^[0-9]+$/) reject("invalid uint64: " token)
    s = token ""
    sub(/^0+/, "", s)
    if (length(s) > 20) reject("uint64 overflow: " token)
    # Multiply four little-endian limbs by ten and add one digit.
    for (i=1; i<=length(s); i++) {
        carry = substr(s,i,1) + 0
        for (j=0; j<4; j++) {
            v = limb[j]*10 + carry
            limb[j] = v % 65536
            carry = int(v/65536)
        }
        if (carry) reject("uint64 overflow: " token)
    }
    out = "h"
    for (j=3; j>=0; j--) out = out sprintf("%04x",limb[j]+0)
    return out
}

function bit64(a,op,b,    digits,out,i,x,y,p,v,sumBits) {
    if (length(a)!=17 || a !~ /^h[0-9a-f]+$/ ||
        length(b)!=17 || b !~ /^h[0-9a-f]+$/) reject("invalid normalized uint64")
    if (op!="&" && op!="|" && op!="^") reject("invalid bit operator: " op)
    digits = "0123456789abcdef"
    out = "h"
    for (i=2; i<=17; i++) {
        x = index(digits,substr(a,i,1))-1
        y = index(digits,substr(b,i,1))-1
        v = 0
        for (p=1; p<=8; p*=2) {
            sumBits = x%2 + y%2
            if (op=="&" ? sumBits==2 : (op=="|" ? sumBits>0 : sumBits==1)) v += p
            x = int(x/2)
            y = int(y/2)
        }
        out = out substr(digits,v+1,1)
    }
    return out
}

function mask64(start,width,    out,i,v) {
    if (start !~ /^[0-9]+$/ || width !~ /^[0-9]+$/) reject("invalid mask bounds")
    sub(/^0+/, "", start)
    sub(/^0+/, "", width)
    if (length(start)>2 || length(width)>2 || width+0<1 || start+width>64)
        reject("mask outside uint64")
    start += 0
    out = "h"
    for (i=63; i>=0; i--) {
        v = 2*v + (i>=start && i<start+width)
        if (i%4==0) {
            out = out sprintf("%x",v)
            v = 0
        }
    }
    return out
}
