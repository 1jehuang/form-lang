# Render the exact SeImage term in address order. One proof per page against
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
# The byte checker has independently validated each external operand. Do
# not now turn that external number into a semantic assumption. Supply the
# encoding form and only its literal tail digits to the Form constructors.
# Opcode, addressed register, ModRM and displacement size are all fixed
# inside those constructors. imBytes checks the resulting entire page.
function code(o,t,f,b,   name,n,w,v,i,a) {
    if (t !~ /^[a-zA-Z0-9]$/) die("invalid tag")
    if (o=="-") return "seRaw me_" t " " cells(b)
    if (o !~ /^[a-zA-Z0-4]$/) die("invalid operation")
    name="io" o t
    if (!known[name]++) print "def " name " (x : SeEncoding so_" o ") : SeSite := x so_" o " me_" t " (refl SoOp so_" o ") (refl MeTag me_" t ")" > lib
    n=length(b)/2; w=0; v=""
    if (o=="v" && n!=1) {
        if (n!=7 && n!=9 && n!=10 && n!=11) die("unexpected alignment")
        v="Align" n
    } else if (o=="C" || o=="P") w=4
    else if (o~/^[H-N]$/) { w=n==2?1:4; v=w==1?"Short":"Near" }
    else if (index("TWZcfil",o)) { w=n==10?8:4; v=w==8?"Wide":"Imm" }
    else if (index("SVYbehkUXadgjmz",o)) {
        w=n==4?1:4; v=w==1?"Byte":"Word"
        if (index("UXadgj",o)) w=0
    } else if (index("nopqrstu",o)) {
        w=n-(o=="n" || o=="o" ? 4 : o=="p" || o=="r" || o=="t" ? 2 : 3)
        if (w!=0 && w!=1 && w!=4) die("bad displacement width")
        v=w==0?"Base":w==1?"Byte":"Word"
    }
    if (n<=w) die("missing instruction")
    a="se_" o v
    if (o!="z") a=a " " number(sprintf("%x",f))
    for (i=n-w;i<n;i++) a=a " ib" substr(b,2*i+1,2)
    return name " (" a ")"
}
function page(   i,s,n,h,text,proof) {
    if (!used) return
    n=lo+0; h="imPage" n; s="seEnd"
    for (i=used;i>0;i--) s="sePush (" site[i] ") (" s ")"
    text=cells(section)
    proof="def " h " : SeImage := " s "\ndef imText" n " : NList := " text "\n" \
          "theorem imBytes" n " : Eq NList (seText " h ") imText" n " := refl NList imText" n "\n" \
          "theorem imLink" n " (b : Nat) : Eq NList (siText (seLink b " h ")) imText" n " := seLinkedText b " h "\n" \
          "theorem imRun" n " (b : Nat) (l r : SeImage) : SiObserved b (seLink b (seAppend l (seAppend " h " r))) := seObserved b (seAppend l (seAppend " h " r))\n" \
          "theorem imAccount" n " (b : Nat) (l r : SeImage) : SqAccounted b (seLink b (seAppend l (seAppend " h " r))) := sqFrom b (seLink b (seAppend l (seAppend " h " r))) (imRun" n " b l r)\n"
    if (!file || size+length(proof)>98000) {
        if (file) close(file)
        file="BoundPage" n ".form"; size=0; print "import BoundDigits" > file
        print file > "pages"
    }
    printf "%s",proof > file; size+=length(proof)
    print "imBytes" n > "expected"; print "imLink" n > "expected"; print "imRun" n > "expected"; print "imAccount" n > "expected"
    lo+=used; used=0; section=""
}
BEGIN {
    rows=row=0
    lib="BoundDigits.form"
    print "import SystemEncoding" > lib
    print "import SystemAccount" > lib
    print "def iDigit (hi lo : Nat) : Nat := add (mul n256 hi) lo" > lib
    for (i=0;i<256;i++) {
        b=sprintf("%02x",i)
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
    rec[rows]=code($4,$5,$7,$8); bytes[rows++]=length($8)/2; next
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
