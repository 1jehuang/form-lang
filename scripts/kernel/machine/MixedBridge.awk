# Load after MixedQuote. Only fixed proof names and numeric quotation data
# enter Form. Every chart inclusion, fetch and transition is checked again.
function emit(line) { print line > target }
function site(j) { return le(j) " " le(pos[j]) " " le(pos[j+1]) " row" j " code" j " run" j }
function state(j) { return "(leafState" j " s)" }
function lane(j,x) { return "(prLane " state(j) " (pmId " oct(x) "))" }
function mxRead(t,x) { return "(prRead " t " (pmId " x "))" }
function mxResult(j,    k,d,x,y,t,f,r) {
    k=op[j]; d=oct(a[j]); x=(k==0 ? word[j] : oct(b[j])); y=oct(c[j]); t=state(j)
    if (k==5) return t
    if (k==4) return "(prStore " t " " mxRead(t,d) " " mxRead(t,x) ")"
    if (k<4) {
        if (k==0) r="(pmWide " x ")"
        if (k==1 || k==2) r="(" (k==1 ? "prAdd" : "prSub") " " mxRead(t,x) " " mxRead(t,y) ")"
        if (k==3) r="(prLoad " t " " mxRead(t,x) ")"
        return "(prSet " t " (pmId " d ") " r ")"
    }
    if (k==21) return "(pmStored " t " " d " " x ")"
    f=lane(j,b[j])
    if (k==18) f="(fun (i : Nat) => prVSub (prVSub nz (n1 nz)) (" f " i))"
    if (k==19) f="(fun (i : Nat) => " mxRead(t,x) ")"
    if (k==20) f="(fun (i : Nat) => prLoad " t " (nadd " mxRead(t,x) " (prVOffset i)))"
    if (k>=22) f="(fun (i : Nat) => prVBin (natSub (pmId " oct(k) ") (add (pow2 four) six)) (" f " i) (" lane(j,c[j]) " i))"
    return "(prGroup " t " (pmId " d ") " f ")"
}
function mxPrice(k) {
    if (k==3) return "(mk one one zero zero zero)"
    if (k==4) return "(mk one zero one zero zero)"
    if (k==5) return "(mk one zero zero zero one)"
    if (k==20) return "(mk one four zero zero zero)"
    if (k==21) return "(mk one zero four zero zero)"
    return "leafUnit"
}
function action(j) {
    emit("def leafState" (j+1) " (s : ProgState) : ProgState := " mxResult(j))
    emit("def leafN" j " : Nat := succ leafN" (j-1))
    emit("theorem leafInclude" (j+1) " (i a c x b : XTape) (op : MVAction) (h : book" (j+1) " mvNil i a c x b op) : leafSheet i a c x b op :=")
    emit("  leafInclude" j " i a c x b op (fun (Z : MVSheet) (head : Z " site(j) ")")
    emit("    (tail : forall (p q r u w : XTape) (v : MVAction), book" (j+1) " mvNil p q r u w v -> Z p q r u w v) => tail i a c x b op h)")
    emit("theorem leafSite" j " : leafSheet " site(j) " := leafInclude" j " " site(j))
    emit("  (fun (Z : MVSheet) (head : Z " site(j) ")")
    emit("    (tail : forall (p q r u w : XTape) (v : MVAction), book" (j+1) " mvNil p q r u w v -> Z p q r u w v) => head)")
}
# Ask only for the primitive representation laws needed by the actual
# operands. The intermediate states, spans, actions and prices are proved.
function port(j,name,type) {
    emit("    (" name j " : " type ")")
    return " " name j
}
function mxScalar(j,k,d,x,y,t,    p,s,u,r) {
    p=world " L " t " " d " " x
    s=" W M R V e A L " t " "; u=" W M R V e zone A L " t " "
    if (k==5) return "pmFence" world " " t
    if (k==0) {
        r="pmLiteral" p port(j,"write","PMWordOut" s d)
        return r port(j,"imm","PMLiteralLaw W M R e L " x)
    }
    r=port(j,"src","PMWordIn" s (k==4 ? d : x))
    if (k==1 || k==2) {
        r=r port(j,"rhs","PMWordIn" s y)
        r=r port(j,"write","PMWordOut" s d)
        return (k==1 ? "pmAdd" : "pmSub") p " " y r (k==1 ? " addLaw" : " subLaw")
    }
    if (k==4) r=r port(j,"value","PMWordIn" s x)
    r=r " area" port(j,"insideCell","area " mxRead(t,k==3 ? x : d))
    if (k==3) {
        r=r port(j,"write","PMWordOut" s d)
        return "pmReadWord" p r port(j,"load","PMLoadOne" s "area")
    }
    r=r port(j,"store","PMStoreOne" s "area")
    return "pmWriteWord" p r port(j,"safe","PMKeepOne" u "area")
}
function premises(j,    k,d,x,y,t,p,r,v) {
    k=op[j]; d=oct(a[j]); x=(k==0 ? word[j] : oct(b[j])); y=oct(c[j]); t=state(j)
    if (k<6) { effect[j]=mxScalar(j,k,d,x,y,t); return }
    p=world " L " t " "; v=" W M R V H g A L " t " "
    if (k>=19 && k<=21) r=port(j,"src","PMWordIn W M R V e A L " t " " x)
    else r=port(j,"src","PMGroupIn" v x)
    if (k==21) {
        r=r port(j,"lanes","PMGroupIn" v d) " holds_yes rangeLaw"
        r=r port(j,"store","PMStoreFour W M R V H e g zone A L " t " " d " " x)
        r=r port(j,"safe","PMKeepFour W M R V H e g zone A " t " " d " " x)
        effect[j]="pmStore" p d " " x r
        return
    }
    if (k==20) r=r " holds_yes rangeLaw"
    if (k>=22) r=r port(j,"rhs","PMGroupIn" v y)
    r=r port(j,"write","PMGroupOut" v d)
    if (k==20) r=r port(j,"load","PMLoadFour W M R V e A L " t)
    if (k>=22) effect[j]="pmBinary" p oct(k) " " oct(k-21) " " d " " x " " y " MVTag_" names[k-21] r " binaryLaw"
    else effect[j]=(k==17 ? "pmMove" : (k==18 ? "pmFlip" : (k==19 ? "pmBroadcast" : "pmLoad"))) p d " " x r (k==18 ? " flipLaw" : "")
}
END {
    if (bad) exit 1
    if (bridge !~ /^\// || !groups) reject("expected vector setup and absolute bridge directory")
    for (i=1;i<rows;i++) {
        if (op[i]==6 || op[i]==7) reject("expected a straight-line mixed program")
        # Preserve all 64 bits. Never cast a wide immediate to an awk number.
        arg=""
        for (j=16;j<24;j++) arg=arg " " oct(S[32*i+j])
        word[i]="(x8" arg ")"
        width[i]="(oWord" arg ")"
        usedOp[op[i]]=1
        if (op[i]>=22) binaryLaw=1
    }
    target=bridge "/mixed-sites.part"
    world=" W M R V H e g zone loc A"
    chain=world " leafSheet leafProgram "
    emit("def leafStart : XTape := " le(pos[1]))
    emit("def leafStop : XTape := " le(pos[rows]))
    emit("def leafText : XTape := xJoin text1 rvEcall")
    emit("def leafSheet : MVSheet := book1 mvNil")
    emit("theorem leafRuns : MPRun clear" groups " bank" groups " leafStart leafStop leafText leafSheet :=")
    emit("  let ground := mvCover mvMeaning bank" groups " certLab certN (oShort b01) certN wire1 text1 book1 part1")
    emit("    leafStop rvEcall mvNil (mvTerminal leafStop);")
    emit("  mpRun clear" groups " bank" groups " leafStart leafStop leafText leafSheet")
    emit("    (mvRun clear" groups " bank" groups " leafStart leafStop leafText leafSheet (mvEnter " oct(groups) " clear" groups " bank" groups " wiped" groups ")")
    emit("      initial (mvExecute mvFollow leafStart leafStop leafText leafSheet ground))")
    emit("")
    emit("theorem leafRows (P : XTape -> Prop) (h : P wire0) : P (mvRows @image) := h")
    emit("theorem leafBytes (P : XTape -> Prop) (h : P (mvBytes @payload)) : P (xJoin (mvHeader clear" groups ") leafText) := h")
    emit("")
    emit("def leafProgram : Program := prDecode @image")
    emit("def leafBefore (s : ProgState) : ProgState := prInit s (pmId " oct(groups) ")")
    emit("def leafAfter (s : ProgState) : ProgState := prFinal (selectedSpec s)")
    emit("def leafUnit : Cost := mk one zero zero zero zero")
    emit("def leafN0 : Nat := zero")
    emit("def leafBill0 : Cost := c0")
    emit("def leafState1 (s : ProgState) : ProgState := leafBefore s")
    emit("theorem leafInclude1 (i a c x b : XTape) (op : MVAction) (h : book1 mvNil i a c x b op) : leafSheet i a c x b op := h")
    for (i=1;i<rows;i++) action(i)
    for (i=1;i<rows;i++) emit("def leafBill" i " : Cost := costAdd " mxPrice(op[rows-i]) " leafBill" (i-1))
    emit("def leafN" rows " : Nat := succ leafN" (rows-1))
    emit("theorem leafPriced (W M R V H : Type1) (e : RVWorld W M R) (g : MVHost W V H)")
    emit("    (zone : W -> Prop) (loc : XTape -> W) (A : ProgState -> M -> R -> V -> Prop)")
    emit("    (L : N -> W -> Prop) (s : ProgState)")
    if (usedOp[1]) emit("    (addLaw : PMAddLaw W M R e L)")
    if (usedOp[2]) emit("    (subLaw : PMSubLaw W M R e L)")
    if (usedOp[3] || usedOp[4]) emit("    (area : N -> Prop)")
    if (usedOp[18]) emit("    (flipLaw : PMFlipLaw W M R e L)")
    if (usedOp[20] || usedOp[21]) emit("    (rangeLaw : PMRangeLaw W M R e L)")
    if (binaryLaw) emit("    (binaryLaw : PMBinaryLaw W M R e L)")
    for (i=1;i<rows;i++) premises(i)
    emit("    (law : RVLaws W M R e) (addr : RVAddress W (rvInc W M R e) loc) (rel : RVRelative W M R e loc)")
    emit("    (inside : RVContains W (rvInc W M R e) zone (loc leafStart) leafText) (sub : MVSubLaw W M R e) (refl : MVRefl W M R e)")
    emit("    (m : M) (r : R) (v : V) (h : H) (ra sp tp : W)")
    emit("    (ready : MVAccept W M R V H e g (mvStart W M R V H e g h))")
    emit("    (read : RVRead W M R e m (loc (oShort b00)) (mvBytes @payload))")
    emit("    (setup : A (leafBefore s) m r (bank" groups " W V (mvHostWrite W V H g) (rvLit W M R e xZero) v)) :")
    emit("    MPFold W M R V H e g (MVReached W M R V H e g (loc leafStart) (loc leafStop) leafText")
    emit("      (mvStart W M R V H e g h) (pmGoal W M R V A (leafAfter s) (loc leafStop)) (pmNever W M R V)) m r v h ra sp tp (loc (oShort b00)) :=")
    emit("  let body" rows " := pmNil" chain "leafN" rows " " state(rows) " leafStop;")
    for (i=rows-1;i>0;i--) {
        n=rows-i-1
        emit("  let body" i " := pmCons" chain "leafN" n " leafN" i " " state(i) " leafN" rows " " state(rows) " leafBill" n " " le(pos[i]) " leafStop")
        emit("    " le(pos[i+1]) " " le(i) " code" i " " oct(op[i]) " " oct(a[i]) " " word[i] " " oct(c[i]) " " width[i] " run" i " " state(i+1) " " mxPrice(op[i]))
        emit("    (eq_refl (prGet leafProgram leafN" i ")) (eq_refl (prGo leafN" (i+1) " " state(i+1) " " mxPrice(op[i]) ")) leafSite" i)
        emit("    (" effect[i] ") body" (i+1) ";")
    }
    emit("  pmPriced" chain "leafN" (rows-1) " s " state(rows) " (leafAfter s)")
    emit("    leafBill" (rows-1) " (prBill (selectedSpec s)) leafStart leafStop " oct(groups))
    emit("    (eq_refl (prGet leafProgram zero)) (eq_refl (prVPlain zero (leafBefore s))) body1 (selectedCorrect s)")
    emit("    clear" groups " leafText bank" groups " wiped" groups " leafRuns law addr rel inside sub refl m r v h ra sp tp ready")
    emit("    (leafBytes (RVRead W M R e m (loc (oShort b00))) read) setup")
    close(target)
}
