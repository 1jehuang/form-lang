# Render the exact SiImage term in address order. One proof per page against
# bytes from the original section (not the decoder); one execution theorem
# for every enclosing image so calls and branches may cross page edges.
function die(s) { print "image proof: " s " at " NR > "/dev/stderr"; bad=1; exit 1 }
function number(x,   i,u) {
    if (x !~ /^[0-9a-f]+$/ || length(x)>16) die("invalid word")
    if (length(x)%2) x="0" x
    u="ib" substr(x,1,2)
    for (i=3;i<=length(x);i+=2) u="(iDigit " u " ib" substr(x,i,2) ")"
    return u
}
function cells(x,   i,v,pad) {
    if (!length(x) || length(x)%2 || x !~ /^[0-9a-f]+$/) die("invalid bytes")
    for (i=1;i<=length(x);i+=2) v=v "ic" substr(x,i,2) " ("
    for (i=1;i<=length(x);i+=2) pad=pad ")"
    return "(" v "nil" pad ")"
}
function code(o,t,   name) {
    if (t !~ /^[A-Za-z0-9]$/) die("invalid tag")
    if (o=="-") return "sxBoundary me_" t
    if (o !~ /^[A-Za-z0-4]$/) die("invalid operation")
    name="io" o t
    if (!known[name]++) print "def " name " : Nat -> Nat -> NList -> SxSite := iSite so_" o " me_" t " (refl MeTag me_" t ")" > lib
    return name
}
function page(   i,s,n,h,text,proof) {
    if (!used) return
    n=lo+0; h="imPage" n; s="siEnd"
    for (i=used;i>0;i--) s="siPush (" site[i] ") (" s ")"
    text=cells(section)
    proof="def " h " : SiImage := " s "\ndef imText" n " : NList := " text "\n" \
          "theorem imBytes" n " : Eq NList (siText " h ") imText" n " := refl NList imText" n "\n" \
          "theorem imRun" n " (b : Nat) (l r : SiImage) : SiObserved b (siAppend l (siAppend " h " r)) := siObserved b (siAppend l (siAppend " h " r))\n"
    if (!file || size+length(proof)>98000) {
        if (file) close(file)
        file="BoundPage" n ".form"; size=0; print "import BoundDigits" > file
        print file > "pages"
    }
    printf "%s",proof > file; size+=length(proof)
    print "imBytes" n > "expected"; print "imRun" n > "expected"
    lo+=used; used=0; section=""
}
BEGIN {
    rows=row=0
    lib="BoundDigits.form"
    print "import SystemText" > lib
    print "def iDigit (hi lo : Nat) : Nat := add (mul n256 hi) lo" > lib
    print "def iSite (o : SoOp) (t : MeTag) (same : Eq MeTag (soTag o) t) : Nat -> Nat -> NList -> SxSite := sxOrd o" > lib
    for (i=0;i<256;i++) {
        b=sprintf("%02x",i)
        print "def ib" b " : Nat := " (i ? "succ ib" sprintf("%02x",i-1) : "zero") > lib
        print "def ic" b " : NList -> NList := cons ib" b > lib
    }
}
FILENAME!="-" {
    if ($1!="site") {
        if (NR==1 && $1=="form-model" && $2==1) next
        if (NR!=2 || $1!="text" || NF!=5) die("invalid image")
        base=$2; required=$3; entry=$4; count=$5; next
    }
    if (NF!=10 || $2!=rows+0 || length($8)>30 || length($8)<2 || length($8)%2 || $7 !~ /^[0-9]+$/) die("invalid site")
    op=code($4,$5); arg=($4=="-" ? "" : " " number($6) " " number(sprintf("%x",$7)))
    rec[rows]=op arg " " cells($8); bytes[rows++]=length($8)/2; next
}
{
    for (i=1;i<=NF;i++) {
        if (++raw<=skip) continue
        if (row>=rows || $i !~ /^[0-9a-f][0-9a-f]$/) die("extra byte")
        section=section $i
        if (++width==bytes[row+0]) {
            width=0; site[++used]=rec[row+0]; row++
            if (used>=32 || length(section)>=300) page()
        }
    }
}
END {
    if (bad) exit 1
    if (!count || rows!=count || row!=count || width || entry>=count || raw!=required+skip) die("missing site or byte")
    page()
    print "def imBase : Nat := " number(base) > lib
    print "def imEntry : Nat := " number(sprintf("%x",entry)) > lib
}
