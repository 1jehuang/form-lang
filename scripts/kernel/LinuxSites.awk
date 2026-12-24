# Join the pinned Linux instruction trace with all and only the rows from
# QuoteImage. Remaining assembler bytes are explicit boundary actions.
function fail(s) { print "LinuxSites: " s " at " a > "/dev/stderr"; failed=1; exit 1 }
function number(x,   i,y) {
    if (x !~ /^[0-9a-f]+$/ || length(x)>8) fail("invalid PC")
    for (i=1; i<=length(x); i++) y=y*16+index("0123456789abcdef",substr(x,i,1))-1
    return y
}
FILENAME==ARGV[1] {
    if (NF!=5 || $1<prior || $2<=$1) fail("unordered rows")
    lo[++rows]=$1; hi[rows]=prior=$2; name[rows]=$3; offset[rows]=$4; size[rows]=$5
    next
}
$1=="padding" { next }
{
    t=$1; a=$2; sub(/:$/,"",a); pc=number(a)
    if (split($0,fields,"\t")!=3) fail("malformed trace")
    b=fields[2]; gsub(/ /,"",b); after=pc+length(b)/2
    if (ended<rows && pc>=lo[ended+1]) {
        j=ended+1
        if (pc==lo[j]) n=0
        if ((n==0 && pc!=lo[j]) || after>hi[j]) fail("split instruction")
        r=offset[j]; $0= a " " fields[3]; sub(/ +<[^>]*>$/, "")
        if (effect($2,$3)!=t) fail("effect mismatch")
        code=template($2,$3,t)
        print a,code,t,arg,size[j],name[j],r > ordinary
        n++; if (after==hi[j]) {ended++; n=0}
    } else {
        if (ended<rows && after>lo[ended+1]) fail("split raw instruction")
        print a,"-",t,"-",0,"@raw",rawCount++,b > boundary
    }
}
END { if (!failed && (!rows || ended!=rows || !rawCount)) fail("incomplete coverage") }
