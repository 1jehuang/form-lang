# Fresh SweepLink output, then: awk -f GuardImage.awk pages expected form-kernel.model guard.sites
# The confirmed source join supplies decimal operands. Only instruction
# length selects a constructor variant. No observed byte supplies a digit.
function fail(msg) {
    bad=1
    print "guard image: " msg " at " FILENAME ":" FNR > "/dev/stderr"
    exit 1
}
function nat(s) { return s~/^(0|[1-9][0-9]*)$/ && s+0<=2147483647 }
function oct(n) {
    if (n<0 || n>255) fail("invalid digit")
    return sprintf("ib%02x",n)
}
function digits(n) { return n<256?oct(n):"(iDigit " digits(int(n/256)) " " oct(n%256) ")" }
function term(op,tag,arg,f,len,    suffix,w,v,t) {
    v=arg
    if (op~/^[SVYmk]$/) {
        if (arg<1 || arg>f || arg%8) fail("invalid slot")
        if (len==4 && arg<=128) { suffix="Byte"; w=1 }
        else if (len==7) { suffix="Word"; w=4 }
        else fail("invalid slot size")
        v=256^w-arg
    } else if (op~/^[WZcl]$/) {
        if (len==7) { suffix="Imm"; w=4 }
        else if (len==10) { suffix="Wide"; w=8 }
        else fail("invalid immediate size")
    } else if (arg || len!=(op=="D"?3:1)) fail("invalid fixed instruction")
    t="(io" op tag " (se_" op suffix " " digits(f)
    while (w>0) {
        t=t " " oct(v%256)
        v=int(v/256)
        w--
    }
    return t "))"
}
BEGIN {
    printf "%s", "" > "guard.units"
    while ((rc=getline name < "sweep.units")>0) {
        if (name!~/^SweepImage[0-9]+$/ || listed[substr(name,11)+0]++) fail("invalid sweep unit")
    }
    if (rc<0) fail("missing sweep.units")
    close("sweep.units")
}
FILENAME==ARGV[1] && /^BoundPage[0-9]+[.]form$/ {
    files[substr($0,10,length($0)-14)+0]=substr($0,1,length($0)-5)
}
FILENAME==ARGV[2] && /^imPage[0-9]+$/ {
    p=substr($0,7)+0
    if (p in files) unit=files[p]
    if (!unit || (np && p<=start[np])) fail("invalid page order")
    start[++np]=p
    page[p]=unit
    if (p in listed) {
        if (unit in root) fail("duplicate sweep root")
        root[unit]="SweepImage" p
        delete listed[p]
    }
}
FILENAME==ARGV[3] && $1=="site" {
    i=$2+0
    if (i!=ns++) fail("site gap")
    while (pos<np && start[pos+1]<=i) pos++
    if (!pos) fail("missing page")
    at[i]=start[pos]
    spec[i]=$9 " " $10 " " $4 " " $5 " " $6 " " $7
    size[i]=length($8)/2
    actual[i]=$8
}
FILENAME==ARGV[4] {
    if (NF!=7 || !nat($1) || !nat($3) || !nat($6) || !nat($7) || $4!~/^[SVWYZmkcDlOyCIJH]$/) fail("invalid guard row")
    i=$1+0
    if (!(i in at) || spec[i]!=$2 " " $3 " " $4 " " $5 " " sprintf("%x",$6) " " $7) fail("model mismatch " i)
    if (seen[i]++) fail("duplicate guard site")
    if ($4~/^[CIJH]$/) next
    p=at[i]
    unit=page[p]
    if (!(unit in root)) {
        root[unit]="SweepImage" p
        print root[unit] > "guard.units"
        fresh++
        out=root[unit] ".form"
        print "import " unit > out
        print "import SweepSite" > out
        close(out)
    }
    out=root[unit] ".form"
    names=root[unit] ".guards"
    t=term($4,$5,$6+0,$7+0,size[i])
    # Fail on a wrong slot before comparing open operand functions.
    bytes="nil"
    if (actual[i]!~/^[0-9a-f]+$/) fail("invalid observed bytes")
    for (k=length(actual[i])-1;k>0;k-=2)
        bytes="(cons ib" substr(actual[i],k,2) " " bytes ")"
    print "theorem giBytes" i " : Eq NList " bytes " (seBytes " t ") := refl NList " bytes >> out
    print "giBytes" i >> names
    proof="giSite" i
    print "theorem " proof " : Eq SeSite (sqSite imPage" p " " oct(i-p) ") " t " := refl SeSite " t >> out
    print proof >> names
    close(out)
    close(names)
    count++
}
END {
    if (bad) exit 1
    for (p in listed) fail("unknown sweep page")
    if (!count) fail("no guard evidence")
    print count,fresh+0 > "guard.metrics"
}
