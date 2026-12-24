# The work and machine link gates establish instruction identity. Here each
# occurrence requires a checked theorem keyed by its literal ordered tags.
function fail(msg) { print "check-effects: line " NR ": " msg > "/dev/stderr"; bad=1; exit 1 }
function dec(v) { return length(v)<=9 && v~/^(0|[1-9][0-9]*)$/ }
function nat(v) {
    if (v<8) return small[v+1]
    return "(add " nat(v%8) " (mul (succ seven) " nat(int(v/8)) "))"
}
function quoteTape(t,   key,name,literal,n,i,x,r,w,p,s,a,b,c,d,k,rep,rd,wr,out) {
    key="T" t
    uses[key]++
    if (uses[key]>1) return
    name=(t=="" ? "empty" : t)
    proof[key]="traffic_" name
    literal="etNil"; n=length(t)
    for (i=n;i;i--) {
        x=substr(t,i,1)
        literal="(etCons me_" x " " literal ")"
        if (x~/[1248]/) r+=x
        if (x~/[Pm]/) r+=8
        if (x=="D") r+=6
        if (x=="T") r+=10
        if (x=="G") r+=512
        w+=store[x]
        if (x~/[rtlouW]/) p+=8
        if (x=="L") p+=40
        if (x=="E") p+=10
        if (x=="k") p+=16
        if (x=="C") s+=2
        if (x~/[wcpPuA]/) s+=8
        if (x=="I") a++
        if (x=="3") a+=4
        if (x=="U") b++
        if (x=="5") b+=2
        if (x=="V") b+=4
        if (x~/[ctjqxXLAJk]/) c++
        if (x~/[DTxXHZLAKJEk]/) d++
    }
    rd=nat(r+p); wr=nat(w+s); out=nat(b); k="zero"
    # REP sites are singleton chunks: no shared count between instructions.
    if (t~/^[MBQRO]$/) {
        k="k"; rep="(add zero " (t~/[QR]/ ? "(mul (succ seven) k)" : "k") ")"
        if (t~/[MRO]/) rd=rep
        if (t~/[MBQ]/) wr=rep
        if (t=="O") out=rep
    }
    print "def tape_" name " : EtTape := " literal
    print "theorem " proof[key] (k=="k" ? " (k : Nat)" : "") " : etCheck tape_" name, k,nat(n),rd,wr,nat(p),nat(s),nat(a),out,nat(c),nat(d),":= etRefl tape_" name,k
}
function bridge(ops,t,   key,i,typed,name) {
    name=(t=="" ? "empty" : t)
    key="bridge_" (ops=="" ? "empty" : ops) "_" name
    if (++pairs[key]>1) return
    typed="etNil"
    for (i=length(ops);i;i--)
        typed="(etCons (soTag so_" substr(ops,i,1) ") " typed ")"
    print "theorem " key " : Eq EtTape tape_" name " " typed " := refl EtTape tape_" name
}
BEGIN {
    split("zero one two three four five six seven",small)
    store["a"]=1; store["b"]=2; store["d"]=4; store["h"]=store["m"]=8
    store["F"]=512; store["Y"]=32
    print "import EffectTape"
    print "import SystemInstruction"
    print "import Equality"
}
NR==1 && /^target=x86-64-system \(not cycles\)$/ { next }
NR==2 && /^finite returning summaries; ordered effects for each prefix including raw bodies$/ { next }
NR==3 && /^ranges = structural bounds;/ { next }
!NF { next }
$0=="local instructions per visit:" { exit }
$1=="machine" {
    if (proc || NF!=4 || !sub(/^module=/,"",$2) || !dec($2) || $2+0<=last+0 ||
        !sub(/^sha256=/,"",$3) || length($3)!=64 || $3!~/^[0-9a-f]+$/ ||
        !sub(/^effects=/,"",$4) || $4!~/^[irw1248abdhctplsjqveoPmuDTFGYMBQROIUVxXHZLAKJSNWCEk35]+$/) fail("invalid machine")
    last=$2; size[last]=length($4); raw+=size[last]; chunk=""
    for (j=1;j<=size[last];j++) {
        tag=substr($4,j,1)
        if (tag~/[MBQRO]/) {
            if (chunk!="") quoteTape(chunk)
            chunk=""; quoteTape(tag); reps++
        } else {
            chunk=chunk tag
            if (length(chunk)==12) { quoteTape(chunk); chunk="" }
        }
    }
    if (chunk!="") quoteTape(chunk)
    next
}
$1=="work" || $1=="raw" {
    if (work && !row) fail("missing rows")
    proc=$2; work=($1=="work"); row=0
    if (proc!~/^[A-Za-z_][A-Za-z0-9_]*$/ || seen[proc]++) fail("invalid procedure")
    if (work) {
        if (NF<5 || NF>6 || $3!~/^instructions=/ || $4!~/^local_frame_bytes=/ || $5!~/^stack_bytes=/) fail("invalid work")
    } else if (NF!=4 || !sub(/^module=/,"",$3) || !($3 in size) || !sub(/^pc=/,"",$4) || !dec($4) || $4+0>=size[$3] || entry[$3,$4]++) fail("invalid raw entry")
    next
}
$1=="row" && work {
    if (!dec($2) || $2+0!=row++ || !sub(/^instructions=/,"",$3) || !dec($3)) fail("invalid row")
    j=4
    if ($j~/^call=[A-Za-z_][A-Za-z_0-9]*$/) j++
    if ($j~/^next=[0-9]+$/) j++
    if ($j~/^branch=[0-9]+$/) j++
    if (j+1!=NF || !sub(/^ops=/,"",$j) || ($3+0 ? length($j)!=$3 || $j!~/^[A-Za-z0-4]+$/ : $j!="-")) fail("invalid row ops")
    if (!sub(/^effects=/,"",$NF) || ($3+0 ? length($NF)!=$3 || $NF!~/^[irw1248abdhctplsjqve]+$/ : $NF!="-")) fail("invalid row effects")
    quoteTape($3+0 ? $NF : "")
    bridge($3+0 ? $j : "", $3+0 ? $NF : ""); rows++; next
}
{ fail("unexpected report record") }
END {
    if (bad) exit 1
    if ((!rows && !raw) || (work && !row)) fail("missing effects")
    for (id in uses) print proof[id],uses[id] > manifest
    for (id in pairs) print id,pairs[id] > manifest
    print rows+0,raw+0,reps+0 > counts
}
