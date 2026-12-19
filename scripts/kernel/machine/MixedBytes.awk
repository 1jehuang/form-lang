# Recover a PROPOSAL from the last declaration of a native proof frame.
# The producer is not trusted for equality. Recompile with the proposed
# literal and require a direct transport of that exact fold to @payload
# in the same admitted call which creates the wire file.
function bad() { print "malformed RVV payload frame" > "/dev/stderr"; exit 1 }
function take(op,v) { if (k[pos]!=op || a[pos]!=v) bad(); pos++ }
{ for (j=1; j<=NF; j++) {
    if (!words++) count=$j+0
    else if (words%2==0) k[++n]=$j+0
    else a[n]=$j+0
} }
END {
    if (words!=1+2*count || n!=count) bad()
    # Seven lambdas; the body is the outermost cons applied to the
    # first binary octet and the recursively quoted tail. De Bruijn
    # indices 1..5 are nil, cons, zero, odd, even respectively.
    pos=n
    while (pos && (k[pos]==1 || k[pos]>=5)) pos--
    pos++
    while (k[pos]==1 && a[pos]==2) {
        take(1,2)
        bits=0; value=0
        while (k[pos]==1 && (a[pos]==4 || a[pos]==5)) {
            if (bits>=8) bad()
            value+=(5-a[pos])*2^bits
            bits++; pos++
        }
        take(1,3)
        for (j=0; j<=bits; j++) take(6,0)
        b[size++]=value
    }
    if (!size || size%4) bad()
    take(1,1)
    for (j=0; j<size; j++) take(6,0)
    for (j=0; j<7; j++) take(5,0)
    take(7,0)
    if (pos!=n+1) bad()
    for (j=0; j<size; j++) print b[j]
}
