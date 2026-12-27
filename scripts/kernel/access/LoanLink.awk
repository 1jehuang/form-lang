function die(message) {
    failed=1
    print "loan linkage: " message > "/dev/stderr"
    exit 1
}
function hex(s,  i,n) {
    if (s !~ /^[0-9a-f]+$/ || length(s)>8) die("invalid address")
    n=0
    for (i=1;i<=length(s);i++) n=16*n+index("0123456789abcdef",substr(s,i,1))-1
    return n
}
function byte(n) {
    if (n<0 || n>255 || n!=int(n)) die("byte or page index out of range")
    return sprintf("ib%02x",n)
}
function octets(s,  k,r) {
    r="nil"
    for (k=length(s)-1;k>0;k-=2) r="(cons ib" substr(s,k,2) " " r ")"
    return r
}
# Same inputs as SweepLink. Each token is an opcode/effect and optional
# decimal operand (positive frame distance, heap offset or immediate).
# Specify complete rows so another write or a changed source cannot hide
# between projections. J always skips to row 16 via empty label 15.
function row(s,  a,k,n,t) {
    n=split(s,a," ")
    for (k=1;k<=n;k++) {
        t=a[k]; token[++count]=t; owner[count]=proc; line[count]=r
        ops[proc,r]=ops[proc,r] substr(t,1,1)
        effects[proc,r]=effects[proc,r] substr(t,2,1)
    }
    r++
}
function plan(name,kind,pair,lane,kindSlot) {
    kindSlot=(name=="loanTake"?32:40)
    proc=name; r=0; flow[name]="flow " name " " kind
    row("xp Qi zs48 Uw8 Xw16")
    row("kr8 q8:24 mw" kindSlot)
    row("kr" kindSlot " ci9 Di Jq")
    row("kr8 q8:8 mw24")
    row("kr24 q8:56 mw" pair)
    row("kr" pair " q8:131080 mw40")
    row(name=="loanDrop"?"kr40 ci1 4i 0i Ei mw40":"kr40 ci1 Ai mw32")
    row("kr" pair " ci0 uh131088")
    row("kr" pair " br" lane " uh131080")
    if (name=="loanTake") {
        row("kr40 ci0 Di Jq")
        row("kr16 ci2048 Ai mw32")
        row("kr32 q8:131080 mw32")
        row("kr32 ci0 Di Jq")
        row("kr24 br8 uh131088")
        row("li0 Ol yt")
    } else {
        row("kr16 ci0 Di Jq")
        row("Sr24 Wi3 Cc")
        row("kr24 ci0 uh48")
        row("kr24 ci0 uh16")
        row("kr32 ci2048 4i 0i Ei mw32")
        row("kr32 Ol yt")
    }
    row(""); row("li0 Ol yt")
}
BEGIN {
    # Literal prefixes keep malformed bytes from forcing reduction of
    # open encoder functions. Form also checks each entire seBytes result.
    code["x"]="55"; code["Q"]="4889e5"; code["z"]="4883ec30"
    code["U"]="48897df8"; code["X"]="488975f0"; code["S"]="488b7d"
    code["k"]="488b45"; code["m"]="488945"; code["b"]="488b4d"
    code["c"]="48c7c1"; code["l"]="48c7c0"; code["W"]="48c7c6"
    code["D"]="4839c8"; code["A"]="4801c8"; code["4"]="31d2"
    code["0"]="4829c8"; code["E"]="480f42c2"; code["C"]="e8"
    code["O"]="c9"; code["y"]="c3"
    code["qByte"]="488b40"; code["qWord"]="488b80"
    code["uByte"]="488948"; code["uWord"]="488988"
    code["JShort"]="75"; code["JNear"]="0f85"
    plan("loanTake","LoanTake",24,32)
    plan("loanDrop","LoanDrop",32,40)
}
FILENAME==ARGV[1] {
    if ($1=="module") module=$2
    if ($1=="flow" && ($2 in flow)) {
        if (module!="PairLoan" || $0!=flow[$2] || bound[$2]++) die("wrong loan flow")
    }
    next
}
FILENAME==ARGV[2] {
    if ($1=="work") proc=$2
    if ($1=="row" && (proc in flow)) {
        r=rows[proc]++; o=ops[proc,r]; e=effects[proc,r]
        want="row " r " instructions=" length(o)
        if (o=="SWC") want=want " call=localShutdown"
        if (r!=14 && r!=16) want=want " next=" (r+1)
        if (o=="kcDJ") want=want " branch=15"
        want=want " ops=" (o?o:"-") " effects=" (e?e:"-")
        if ($0!=want) die("unexpected work: " $0)
    }
    next
}
FILENAME==ARGV[3] && /^BoundPage[0-9]+[.]form$/ {
    file[substr($0,10,length($0)-14)+0]=substr($0,1,length($0)-5)
    next
}
FILENAME==ARGV[4] && /^imPage[0-9]+$/ {
    start=substr($0,7)+0
    if (start in file) unit=file[start]
    if (!unit || (np && start<=beg[np])) die("unordered pages")
    page[start]=unit
    beg[++np]=start
    next
}
FILENAME==ARGV[5] && $1=="site" {
    i=$2+0
    if (i!=sites++) die("ordinal gap")
    addr[i]=hex($3)
    if ($9=="localShutdown" && !shutdown) shutdown=i
    if (!($9 in flow)) next
    n++; t=token[n]; op=substr(t,1,1)
    if (NF!=10 || $9!=owner[n] || $10!=line[n] || $4 $5!=substr(t,1,2) || $7!=48 ||
        (n>1 && $9==owner[n-1] && i!=at[n-1]+1)) die("unexpected site " i)
    if ($10==16 && $4=="l") skip[$9]=i
    while (pi<np && beg[pi+1]<=i) pi++
    if (!pi || $8!~/^[0-9a-f]+$/) die("invalid site")
    at[n]=i; pg[n]=beg[pi]; data[n]=$8; operand[n]=hex($6)
}
function prove(n,  p,u,out,i,t,op,x,k,w,s,z,term,bs,literal) {
    p=pg[n]; i=at[n]; t=token[n]; op=substr(t,1,1); x=substr(t,op=="q"?4:3)+0
    if (op=="J" || op=="C") {
        z=(op=="J"?skip[owner[n]]:shutdown)
        if (!z || operand[n]!=z) die("wrong destination")
        w=(op=="J" && line[n]!=2?1:4)
        s=(op=="C"?"":w==1?"Short":"Near")
        x=addr[z]-addr[i+1]
        if (x < -(256^w)/2 || x >= (256^w)/2) die("bad displacement")
        if (x<0) x+=256^w
    } else {
        if (operand[n]!=x) die("wrong operand " i)
        if (op~/[kbmS]/) { s="Byte"; w=1; x=256-x }
        if (op~/[zUX]/) s="Byte"
        if (op~/[clW]/) { s="Imm"; w=4 }
        if (op~/[qu]/) { s=(x<128?"Byte":"Word"); w=(x<128?1:4) }
    }
    term="(io" substr(t,1,2) " (se_" op s " ib30"
    literal=code[op (op~/[quJ]/?s:"")]
    if (!literal) die("no encoding for " t)
    for (k=0;k<w;k++) {
        term=term " " byte(x%256)
        literal=literal sprintf("%02x",x%256)
        x=int(x/256)
    }
    literal=octets(literal)
    term=term "))"
    if (!(i+1 in addr) || length(data[n])!=2*(addr[i+1]-addr[i])) die("bad instruction width")
    if (!(page[p] in part)) {
        u="LoanSite" p; part[page[p]]=u
        print u > "loan.units"
        print "import " page[p] "\nimport SweepSite" > (u ".form")
    }
    out=part[page[p]]
    print "lqEncoded" n "\nlqSite" n > (out ".roots")
    bs=octets(data[n])
    print "theorem lqEncoded" n " : Eq NList " bs " (seBytes " term ") := trans NList " bs " " literal " (seBytes " term ") (refl NList " bs ") (refl NList " literal ")" > (out ".form")
    print "theorem lqSite" n " : Eq SeSite (sqSite imPage" p " " byte(i-p) ") " term " := refl SeSite " term > (out ".form")
}
END {
    if (failed) exit 1
    for (proc in flow) if (!bound[proc] || rows[proc]!=17) die("missing " proc)
    if (n!=count) die("incomplete sites")
    for (n=1;n<=count;n++) prove(n)
}
