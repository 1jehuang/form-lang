# units first, then BoundSize*.form in any order. Sizes guide proof search only.
function fail() {
    print "invalid extent input: " FILENAME ":" FNR > "/dev/stderr"
    failed=1
    exit 1
}
FILENAME==ARGV[1] {
    if (whole) fail()
    if ($0=="BoundWhole.form") { whole=1; next }
    if ($0 !~ /^BoundUnit(0|[1-9][0-9]*)\.form$/) fail()
    id=substr($0,10,length($0)-14)
    if (count ? id+0<=prev : id!="0") fail()
    prev=id+0
    leaf[++count]="octets" id
    wanted[leaf[count]]=1
    next
}
$1=="def" && $2 ~ /^octets/ {
    if (!($2 in wanted) || ($2 in size)) fail()
    for (i=6;i<=NF;i++) {
        if ($i=="(add") continue
        if ($i !~ /^ib[0-9a-f][0-9a-f]\)*$/) fail()
        size[$2]+=16*digit(substr($i,3,1))+digit(substr($i,4,1))
    }
}
function digit(c) { return index("0123456789abcdef",c)-1 }
function bits(n) { return n ? "(n" n%2 " " bits(int(n/2)) ")" : "nz" }
# Same midpoint as Install.awk. Return proof and leave expression and sum in globals.
function tree(l,r,   m,a,b,x,s) {
    if (l==r) {
        expr=leaf[l]
        if (!(expr in size)) fail()
        total=size[expr]
        return "(geLeaf " expr " " bits(total) " decide)"
    }
    m=int((l+r)/2)
    a=tree(l,m); x=expr; s=total
    b=tree(m+1,r)
    expr="(add " x " " expr ")"
    total+=s
    return "(geeJoin " (l==1 && r==count ? "(alBits 0x7eb92)" : bits(total)) " " a " " b " decide)"
}
END {
    if (failed) exit 1
    if (!whole || count!=268) fail()
    proof=tree(1,count)
    print "import BoundWhole\nimport AccessLiteral"
    print "theorem geLeaf (x : Nat) (a : N) (h : Holds (beq x (val a))) : Eq Nat x (val a) := beq_sound x (val a) h"
    print "theorem geeJoin {x y : Nat} {a b : N} (c : N) (p : Eq Nat x (val a)) (q : Eq Nat y (val b)) (e : Holds (neq (nadd a b) c)) : Eq Nat (add x y) (val c) :="
    print "  @eq_trans Nat (add x y) (add (val a) (val b)) (val c)"
    print "    (@eq_subst Nat x (val a) (fun (z : Nat) => Eq Nat (add x y) (add z (val b))) p (@eq_congr Nat Nat y (val b) (add x) q))"
    print "    (@eq_trans Nat (add (val a) (val b)) (val (nadd a b)) (val c) (@eq_symm Nat (val (nadd a b)) (add (val a) (val b)) (nadd_sound a b)) (neq_sound (nadd a b) c e))"
    print "theorem geExtent : Eq Nat " expr " (alLit 0x7eb92) :=\n  " proof
}
