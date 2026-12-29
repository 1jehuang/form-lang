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
# Abstract over frame and operand digits once per format. Its proof must
# reduce through the semantic dispatcher, not a second encoding table.
function equation(o,v,t,mode,w,   name,j,vars,site) {
    name="emit" o t mode
    if (!(name in witnessed)) {
        witnessed[name]=1
        for (j=1;j<=w;j++) vars=vars " " substr("abcdefgh",j,1)
        site="(io" o t " (se_" o v (o=="z"?"":" k") vars "))"
        print "theorem " name " (k" vars " : Nat) : LcOne so_" o " (lc" mode " k" vars ") " site " := fun (r : SeImage) => refl SeImage (sePush " site " r)" > lib
    }
    return name
}
# The byte checker has independently validated each external operand. Do
# not now turn that external number into a semantic assumption. Supply the
# encoding form and only its literal tail digits to the Form constructors.
# Opcode, addressed register, ModRM and displacement size are all fixed
# inside those constructors. imBytes checks the resulting entire page.
function code(o,t,f,b,   name,n,w,v,i,a,mode,args) {
    if (t !~ /^[a-zA-Z0-9]$/) die("invalid tag")
    if (o=="-") {
        field[rows+0]="lcForeign " cells(b)
        derive[rows+0]="lcBoundary me_" t " " cells(b)
        return "seRaw me_" t " " cells(b)
    }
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
    # Check the site's introduction rule on the observed encoding. Its
    # arguments must agree with the independent fields in imProduce.
    mode=w==0?"Bare":w==1?"Byte":w==4?"Word":"Wide"
    if (index("UXadgj",o)) mode=(v=="Byte"?"Home8":"Home32")
    if (o=="v" && n!=1) mode="Pad" n
    for (i=n-w;i<n;i++) args=args " ib" substr(b,2*i+1,2)
    a=number(sprintf("%x",f))
    derive[rows+0]="lcCons (" equation(o,v,t,mode,w) " " (o=="z"?"ib00":a) args ")"
    return name " (se_" o v (o=="z"?"":" " a) args ")"
}
# Re-issue the operand field from the *plan*. Only placement and the
# assembler's choice of legal widths come from the layout. The field side
# never inspects the bytes of an ordinary instruction. Keep immediates in
# hex throughout: converting even one complete word to an awk number loses
# low bits above 2^53. Addresses and ordinals are checked u32 quantities.
function address(x,   i,u) {
    if (length(x)>8 || x !~ /^[0-9a-f]+$/) die("invalid address")
    for (i=1;i<=length(x);i++) u=16*u+index("0123456789abcdef",substr(x,i,1))-1
    return u+0
}
function relative(x) {
    if (x < -2147483648 || x > 2147483647) die("displacement out of range")
    return x<0 ? "ffffffff" sprintf("%08x",4294967296+x) : sprintf("%x",x)
}
function literal(x,w,   i,k,hi,args) {
    if (x !~ /^(0|[1-9a-f][0-9a-f]*)$/ || length(x)>16) die("invalid literal")
    x=substr("0000000000000000",1,16-length(x)) x
    k=16-2*w; hi=substr(x,1,k)
    if (substr(x,k+1,1)~/[89a-f]/ ? hi~/[^f]/ : hi~/[^0]/) die("literal does not fit")
    for (i=15;i>k;i-=2) args=args " ib" substr(x,i,2)
    return args
}
function planned(k,   o,x,f,n,u,w,mode) {
    o=action[k]; x=operand[k]; f=number(sprintf("%x",frame[k]))
    n=at[k+1]-at[k]
    if (n<1 || n>15) die("invalid placement")
    if (o=="-") return field[k]
    if (o~/^[CH-N]$/) {
        u=address(x)
        if (u>=rows) die("unknown target")
        x=relative(at[u]-at[k+1]); w=(o!="C" && n==2) ? 1 : 4
    } else if (o=="P") {
        x=relative(address(x)-at[k+1]); w=4
    } else if (index("TWZcfil",o)) w=n==10 ? 8 : 4
    else if (index("SVYbehkm",o)) {
        x=relative(-address(x)); w=n==4 ? 1 : 4
    } else if ((u=index("UXadgj",o))) {
        if (address(x)!=8*u) die("wrong argument home")
        mode=n==4 ? "Home8" : "Home32"
    } else if (o=="z") {
        f="ib00"; w=n==4 ? 1 : 4
    } else if (index("nopqrstu",o)) {
        w=n-(index("no",o) ? 4 : index("prt",o) ? 2 : 3)
        if (w!=0 && w!=1 && w!=4) die("invalid addressing mode")
        if (!w && ":" x!=":0") die("unexpected displacement")
    } else if (o=="v" && n!=1) mode="Pad" n
    if (!mode) mode=w==8 ? "Wide" : w==4 ? "Word" : w==1 ? "Byte" : "Bare"
    return "lcData (lc" mode " " f (w ? literal(x,w) : "") ")"
}
# Attach a term selected by the source ledger to the first site of each
# ordinary row. Do not split a row, accept a partial match, or let a raw
# boundary consume an ordinary row. Form, not this partitioner, checks the
# operation choice at each site, including every load and argument move.
function bind(k,op,tag,owner,ord,   key,w) {
    if (owner=="@raw") {
        if (remaining || (op!="-" && op!="v")) die("bad boundary")
        action[k]=op
        prefix[k]=op=="-" ? "lrRaw me_" tag " (" : "lrNext so_v ("
        suffix[k]=")"
    } else {
        key=owner SUBSEP ord
        if (!remaining) {
            if (!(key in program)) die("missing or repeated work row")
            # Keep the kernel's paging witnesses local. Start a fresh unit
            # at a source row before the first masks window, so changes to
            # the archive loader don't re-cut all later pages. This is only
            # a grouping decision: no site, byte or row is consumed here.
            if (owner=="stackVector" && ord==12) restart[k]=1
            # Anchor the RAM-page and allocator proofs at fsProgram. Growth
            # in the terminal paths must not cut the pgSpare/pgTakeUser
            # boundary across two source units. Leave all size checks intact.
            if (owner=="fsProgram" && ord==0) restart[k]=1
            w=program[key]; delete program[key]
            prefix[k]=startOp[w]; suffix[k]=endOp[w]
            remaining=length(w); current=key; selected=w
        }
        if (current!=key || op=="-") die("split work row")
        action[k]=substr(selected,length(selected)-remaining+1,1)
        remaining--
    }
    if (!remaining) edge[k]=1
}
# Join the pages in a source unit in address order. Keep the equations
# separate from the byte and operation equalities so each is checked once.
function joinPage(n,   j) {
    if (parts++) {
        j="def imImage" n " : SeImage := seAppend " image " imPage" n "\n" \
          "def imOps" n " : LrOps := sjConcat " ops " imPlan" n "\n" \
          "def imSeq" n " : NList := siJoin " seq " imText" n "\n" \
          "def imInputs" n " : LcFields := lcAppend " inputs " imFields" n "\n" \
          "theorem imJoin" n " : SjPage imImage" n " imOps" n " imSeq" n " := sjJoin " image " imPage" n " " ops " imPlan" n " " seq " imText" n " " receipt " imReceipt" n "\n"
        printf "%s",j > file; size+=length(j)
        image="imImage" n; ops="imOps" n; seq="imSeq" n; inputs="imInputs" n; receipt="imJoin" n
    } else {
        image="imPage" n; ops="imPlan" n; seq="imText" n; inputs="imFields" n; receipt="imReceipt" n
    }
}
function closeUnit(   args) {
    if (!file) return
    args=image " " ops " " seq
    print "theorem imReady" first " : SgReady " args " := sgReady " args " " receipt > file
    close(file); parts=0
}
function page(   i,s,n,h,text,plan,p,t,r,a,c,ctx,link,proof,fields,law) {
    if (!used) return
    n=lo+0; h="imPage" n; s="seEnd"; plan="lrNil"
    fields="lcEnd"; law="lcEmpty"
    for (i=used;i>0;i--) {
        law=derive[n+i-1] " (" law ")"
        fields=planned(n+i-1) " (" fields ")"
        s="sePush (" site[i] ") (" s ")"
        if ((n+i-1) in prefix) plan=prefix[n+i-1] plan suffix[n+i-1]
    }
    text=cells(section); p="imPlan" n; t="imText" n; r="imReceipt" n
    a=h " " p " " t; c="imProgram" n; ctx=" (b : Nat) (l r : SeImage) : "
    link="b (sgIn b l " c " r)"
    proof="def " h " : SeImage := " s "\ndef " t " : NList := " text "\n" \
          "def " p " : LrOps := " plan "\n" \
          "theorem imBytes" n " : Eq NList (seText " h ") " t " := refl NList " t "\n" \
          "theorem imMatch" n " : Eq LrOps (lrRead " h ") " p " := refl LrOps " p "\n" \
          "def imFields" n " : LcFields := " fields "\n" \
          "theorem imProduce" n " : LcBuild lcIssue " h " " p " imFields" n " := iAccept (" law ") imFields" n " (refl LcFields imFields" n ")\n" \
          "theorem " r " : SjPage " a " := sjPage " a " imMatch" n " imBytes" n "\n" \
          "def " c " : SeImage := sgBuild " h " " p "\n" \
          "theorem imCompile" n " : Eq SeImage " c " " h " := sjRebuild " a " " r "\n" \
          "theorem imLink" n " (b : Nat) : Eq NList (siText (seLink b " c ")) " t " := sjLink " a " " r " b\n" \
          "theorem imTape" n " : TmExact " h " " p " := tmFrom " h " " p " imMatch" n "\n" \
          "theorem imRun" n ctx "SiObserved " link " := siObserved " link "\n" \
          "theorem imAccount" n ctx "SqAccounted " link " := sqFrom " link " (imRun" n " b l r)\n" \
          "theorem imResume" n ctx "ShContinuous " link " := shFrom " link " (imRun" n " b l r)\n" \
          "theorem imProtect" n ctx "SyText " link " := syFrom " link " (szFrom " link " (imRun" n " b l r))\n" \
          "theorem imDirect" n " : SgDirect " h " " p " := sgDirect " h " " p " imMatch" n "\n" \
          "theorem imVisible" n " : SgVisible " h " " p " := sgVisible " h " " p " imDirect" n "\n"
    if (!file || restart[n] || size+length(proof)>98000) {
        closeUnit(); first=n
        file="BoundPage" n ".form"; size=0; print "import BoundDigits" > file
        print file > "pages"
    }
    printf "%s",proof > file; size+=length(proof)
    joinPage(n)
    lo+=used; used=0; section=""
}
BEGIN {
    plans(ledger,probe)
    rows=row=0
    lib="BoundDigits.form"
    print "import SystemEncoder" > lib
    print "import BoundRecipe" > lib
    print "import SystemDerivation" > lib
    # Infer d from the observed site's typed introduction rules. Compare
    # the planned fields to d structurally *before* reducing LcBuild. On
    # bad 64-bit words the latter would expand an enormous unary numeral.
    print "theorem iAccept {i : SeImage} {p : LrOps} {d : LcFields} (h : LcBuild lcIssue i p d) (a : LcFields) (e : Eq LcFields d a) : LcBuild lcIssue i p a := e (fun (x : LcFields) => LcBuild lcIssue i p x) h" > lib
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
    bind(rows+0,$4,$5,$9,$10)
    at[rows]=address($3); operand[rows]=$6; frame[rows]=$7
    if (rows+1==count) at[count]=address(base)+required
    rec[rows]=code($4,$5,$7,$8); bytes[rows++]=length($8)/2; next
}
{
    for (i=1;i<=NF;i++) {
        if (++raw<=skip) continue
        if (row>=rows || $i !~ /^[0-9a-f][0-9a-f]$/) die("extra byte")
        section=section $i
        if (++width==bytes[row+0]) {
            width=0; site[++used]=rec[row+0]; row++
            if ((used>=32 || length(section)>=300 || restart[row]) && edge[row-1]) page()
        }
    }
}
END {
    if (bad) exit 1
    if (!count || rows!=count || row!=count || width || entry>=count || raw!=required+skip) die("missing site or byte")
    if (remaining || length(program)) die("unconsumed work rows")
    page(); closeUnit()
    print "def imBase : Nat := " number(base) > lib
    print "def imEntry : Nat := " number(sprintf("%x",entry)) > lib
}
