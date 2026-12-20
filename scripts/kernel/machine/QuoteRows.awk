# Print two different terms per statement. The type names the exact ELF
# slice and the source operation. The witness applies only the Form
# instruction lemmas; no assembler listing, emulator or proof search.
function le32(x,    a,b,c,d) {
    if (x < -2147483648 || x > 2147483647) reject("out of rel32 range")
    if (x<0) x+=4294967296
    a=x%256; x=int(x/256); b=x%256; x=int(x/256); c=x%256; d=int(x/256)
    return sprintf("b%02x b%02x b%02x b%02x",a,b,c,d)
}
function byte8(n) {
    if (n < -128 || n > 127) reject("out of signed byte range")
    return sprintf("b%02x",n<0?n+256:n)
}
function tape(a,n,    i,s,l) {
    if (n<1 || a<textLo || a>textHi-n) reject("short instruction")
    if (n>10) {
        l=int(n/2)
        return "(xJoin " tape(a,l) " " tape(a+l,n-l) ")"
    }
    s="(x" n
    for (i=0;i<n;i++) s=s " b" octet[a+i]
    return s ")"
}
function take(n) { pc+=n; return proving?tape(pc-n,n):"" }
function shortDisp(x) { return x>=-128 && x<128 }
function signedWord(n,short) { return short ? "(xS8 " byte8(n) ")" : "(xS32 " le32(n) ")" }
function xargs(h,n,    t,i) {
    for (i=16;i>=18-2*n;i-=2) t=t (i==16?"":" ") "b" substr(h,i,2)
    return t
}
function is32(h) { return h~/^h(00000000[0-7]|ffffffff[89a-f])/ }
function is8(h) { return h~/^h(00000000000000[0-7]|ffffffffffffff[89a-f])/ }
function home(s) {
    if (s!~/^s[0-9]+$/ || substr(s,2)+0>=slots) reject("invalid slot " s)
    return -8*(1+substr(s,2))
}

# Parts are accumulated left to right. Their bytes are read directly from
# the executable even when the operand is the same as a preceding one.
function readVal(reg,v,    n,z,d,a,b,t) {
    if (substr(v,1,1)=="s") {
        d=home(v); z=shortDisp(d); b=take(z?4:7)
        if (!proving) return ""
        a=z?byte8(d):le32(d)
        t="(xSlot " signedWord(d,z) ")"
        evidence=evidence " (read" reg (z?8:32) " " a ")"
    } else {
        if (length(v)!=17 || v!~/^h[0-9a-f]+$/) reject("bad operand")
        z=is32(v); b=take(z?7:10)
        if (!proving) return ""
        a=xargs(v,z?4:8)
        t="(xImm (" (z?"xS32":"x8") " " a "))"
        evidence=evidence " (mov" reg (z?32:64) " " a ")"
    }
    parts=parts " " b
    return t
}
function putVal(s,    d,z,b) {
    d=home(s); z=shortDisp(d); b=take(z?4:7)
    if (!proving) return ""
    parts=parts " " b
    evidence=evidence " (saveax" (z?8:32) " " (z?byte8(d):le32(d)) ")"
    return signedWord(d,z)
}
function ins(b,op,w) {
    parts=parts " " b
    evidence=evidence " (XBody_ins " b " (" op ") (XIns_" w "))"
}
function memory(mode,w,h,    n,d,r,b,a) {
    n=(mode=="Load"?readSize[w]:writeSize[w])
    if (!n || !is32(h)) reject("bad memory operand")
    d=(h=="h0000000000000000"?0:(is8(h)?8:32))
    b=take(n+d/8)
    if (!proving) return ""
    a=d?" " xargs(h,d/8):""
    r=d?"(xS" d a ")":"xZero"
    parts=parts " " b
    evidence=evidence " (XBody_memory " b " (x" mode " b0" w/8 " " r ") (XMemory_" tolower(mode) w "D" d a "))"
    return r
}
# Record the absolute PC (not a file offset) with the block at that PC.
function site(at,n) {
    return "(x8 " le32(at) " b00 b00 b00 b00) " tape(at,n)
}
function claim(kind,args,view,lemma,okArgs,guard,writes,origin,    stmt,loc,input,call,obs,used,proof,decision) {
    if (!proving) return
    stmt="s" kind args
    if (args!="") stmt="(" stmt ")"
    loc=site(start,pc-start)
    input=kind=="Capture"?"xKeep":(kind~/^Enter[0-6]$/?"xArg" substr(kind,6):"xDrop")
    call=kind~/^Call[0-6]$/
    obs=call?"xArg" substr(kind,5):(view?view:"xDrop")
    used=call?"(xThen " stmt " " obs ")":stmt
    proof=" (x" (lemma?lemma:kind) "OK" (lemma?okArgs:args) parts evidence ")"
    proof=proof " (xReads" kind args ") xVisible" substr(obs,2)
    if (guard=="") {
        if (call || kind=="EnterBare" || kind=="Enter0") guard="fTop"
        else if (kind~/^Enter[1-6]$/) guard="f" kind
        else if (kind=="Jump" || kind=="Branch" || kind=="Return") guard="fNone"
        else reject("missing write footprint for " kind)
    }
    if (writes=="") writes="(f" kind "OK" args ")"
    # The decision and write proof are indexed by the *same* mask. A wrong
    # address, width or decision term is rejected by the Form checker.
    decision=guard
    if (!sub(/^\(f/,"(l",decision)) sub(/^f/,"l",decision)
    if (kind=="Store") {
        # Supply the same address operand to the guard transport proof.
        if (!sub(/^\(xSlot /,"(lCell ",origin) && !sub(/^\(xImm /,"(lImm ",origin))
            reject("unrepresented store address")
        decision=substr(decision,1,length(decision)-1) " lWidth" substr(args,4,1) " " origin ")"
    }
    emit("DReady " loc " " input " " obs " " used " " guard " := " \
         (call?"dClaimCall ":"dClaim ") loc " " (call?"":input " ") obs " " stmt " " guard proof " " writes " " decision \
         (call?"":" d" substr(input,2)) " d" substr(obs,2))
    if (kernel && call) zLinked(kind,obs,used)
    if (kernel && kind~/^Enter/) zPrologue(kind,input,used,guard)
}
function binary(f,    u,v,w,d,k) {
    u=readVal("ax",f[4]); v=readVal("cx",f[5]); k=f[3]
    if (!(k in aluSize)) reject("bad operator " k)
    pc+=aluSize[k]; d=putVal(f[2])
    if (!proving) return
    w=" " u " " v " " d
    claim("Binary"," " calc[k] w,"",proof[k],w,"(fSlot " d ")","(" aluGuard[k] w ")")
}
function enter(arity,size,    n,z,b,d) {
    n=16*int((size+1)/2); pc+=4
    if (!n) { claim("EnterBare",""); return }
    z=shortDisp(n); b=take(z?4:7); pc+=4*arity
    if (!proving) return
    d=signedWord(n,z); ins(b,"xAlloc " d,"alloc" (z?8:32) " " (z?byte8(n):le32(n)))
    claim("Enter" arity," " d)
}
function transfer(f,n,    cmp,d,z,v,w,b,a,i,s,name,key) {
    if (f[1]=="call") {
        name=f[2]
        for (i=3;i<=n;i++) {
            zArg[i-2]=readVal(argReg[i-2],f[i]); s=s " " zArg[i-2]
        }
        b=take(5)
        if (!proving) return
        if (!(name in signature) || signature[name]!=n-2) reject("unresolved call " name)
        d=entry[name]-pc; a=le32(d)
        parts=parts " " b; evidence=evidence " (XExit_call " a ")"
        claim("Call" (n-2),s " (xS32 " a ")")
        fixup(start,pc,"xDrop","xArg" (n-2),"fTop",n==2?"raCall0":"(raCall" (n-2) s ")",entry[name])
        return
    }
    cmp=(f[1]=="branch")
    if (cmp) {
        v=readVal("ax",f[3]); w=readVal("cx",f[4]); pc+=3
        s=" cc" cc[f[2]] " " v " " w
    }
    # GNU short/long relaxation selects a proof constructor, never an
    # unchecked target. The signed distance comes from the local label.
    z=cmp?("h" octet[pc]!="h0f"):("h" octet[pc]=="heb")
    b=take(z?2:(cmp?6:5))
    if (!proving) return
    key=owner SUBSEP f[n]
    if (!(key in label) || !(key in boundLabel)) reject("bad branch target " f[n])
    d=label[key]-pc
    parts=parts " " b
    evidence=evidence " (XExit_" (cmp?"j" cc[f[2]]:"jump") (z?8:32) " " (z?byte8(d):le32(d)) ")"
    claim(cmp?"Branch":"Jump",s " " signedWord(d,z))
    fixup(start,pc,"xDrop","xDrop","fNone",cmp?"(raTest" s ")":"raJump",label[key])
}
function translate(line,    f,n,k,u,v,w,d,t,b) {
    start=pc; parts=""; evidence=""
    n=split(line,f," "); k=f[1]
    if (k=="enter") enter(f[3],f[4])
    else if (k=="binary") binary(f)
    else if (k=="jump" || k=="branch" || k=="call") transfer(f,n)
    else if (k=="capture") { d=putVal(f[2]); claim("Capture"," " d,"","","","(fSlot " d ")") }
    else if (k=="assign") { v=readVal("ax",f[3]); d=putVal(f[2]); claim("Assign"," " v " " d,"","","","(fSlot " d ")") }
    else if (k=="leave") { v=readVal("ax",f[2]); pc+=2; claim("Return"," " v,"xKeep") }
    else if (k=="addr") {
        if (!proving) { pc+=7; putVal(f[2]); return }
        if (!(f[3] in globalAddress)) reject("non-data address " f[3])
        b=take(7); d=globalAddress[f[3]]-pc; t=signedWord(d,0)
        ins(b,"xLEA " t,"lea " le32(d)); w=putVal(f[2]); claim("Address"," " t " " w,"","","","(fSlot " w ")")
        fixup(start,pc,"xDrop","xDrop","(fSlot " w ")","(raData " w ")",globalAddress[f[3]],w)
    } else if (k=="load") {
        v=readVal("ax",f[4]); d=memory("Load",f[3],f[5]); w=putVal(f[2])
        claim("Load"," b0" f[3]/8 " " v " " d " " w,"","","","(fSlot " w ")")
    } else if (k=="store") {
        u=readVal("ax",f[3]); v=readVal("cx",f[4]); d=memory("Store",f[2],f[5])
        claim("Store"," b0" f[2]/8 " " u " " v " " d,"","","","(fTarget b0" f[2]/8 " " u " " d ")","",u)
    } else reject("unsupported statement: " line)
}
BEGIN {
    split("di si dx cx r8 r9",argReg," ")
    readSize[8]=4; readSize[16]=4; readSize[32]=2; readSize[64]=3
    writeSize[8]=2; writeSize[16]=3; writeSize[32]=2; writeSize[64]=3
    cc["=="]="Eq"; cc["!="]="Ne"; cc["<"]="Lt"; cc[">"]="Gt"; cc["<="]="Le"; cc[">="]="Ge"
    aluSize["+"]=3; proof["+"]="Add"; calc["+"]="(sOp b01)"; aluGuard["+"]="fOpOK b01"
    aluSize["-"]=9; proof["-"]="Sat"; calc["-"]="sSat"; aluGuard["-"]="fSatOK"
    aluSize["-%"]=3; proof["-%"]="Wrap"; calc["-%"]="(sOp b02)"; aluGuard["-%"]="fOpOK b02"
    aluSize["*"]=4; proof["*"]="Mul"; calc["*"]="(sOp b03)"; aluGuard["*"]="fOpOK b03"
    aluSize["/"]=5; proof["/"]="Div"; calc["/"]="(sUnsigned b01)"; aluGuard["/"]="fUnsignedOK b01"
    aluSize["%"]=8; proof["%"]="Rem"; calc["%"]="(sUnsigned b02)"; aluGuard["%"]="fUnsignedOK b02"
    aluSize["&"]=3; proof["&"]="And"; calc["&"]="(sOp b04)"; aluGuard["&"]="fOpOK b04"
    aluSize["|"]=3; proof["|"]="Or"; calc["|"]="(sOp b05)"; aluGuard["|"]="fOpOK b05"
    aluSize["^"]=3; proof["^"]="Xor"; calc["^"]="(sOp b06)"; aluGuard["^"]="fOpOK b06"
    aluSize["<<"]=3; proof["<<"]="Shl"; calc["<<"]="(sOp b07)"; aluGuard["<<"]="fOpOK b07"
    aluSize[">>"]=3; proof[">>"]="Shr"; calc[">>"]="(sOp b08)"; aluGuard[">>"]="fOpOK b08"
}
