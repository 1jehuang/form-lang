import FormLang.Architecture.ServicePlatformExitCursor

/-! Exact instruction accounting for completed serial rows. As in ServicePortLog,
invert the actual run. Each status read pays for its entire three-step poll,
leaving only a nibble-dependent cost outside the polling loop. -/
namespace FormLang.Architecture.ServicePlatformFinalClock
open Backend.X64 Backend.X64.Dispatch BootPair BootWrapped BootInterrupt BootSerialAccess
open BootSerialReturn
variable {lsr : Nat → Nat} {s t z : S} {i : Bool} {k n : Nat}

variable {N j : Nat}

private def Tail (lsr : Nat → Nat) (s z : S) (N j : Nat) :=
  ∃ m, BootSerialReturn.Run lsr fixed s z m ∧ z.pc = outer.ra ∧ m + j + 3*s.reads = N

private theorem peel {p op len} (r : BootSerialReturn.Run lsr fixed s z n) (endpc : z.pc = outer.ra)
    (pc : s.pc = p) (f : fixed p = some (op,len)) :
    ∃ m, n = m+1 ∧ BootSerialReturn.Run lsr fixed (BootSerialReturn.exec lsr op len s) z m := by
  cases r with
  | refl => rw [← pc,endpc] at f; have : fixed outer.ra = none := (by decide); simp [this] at f
  | step a r => rw [pc,f] at a; cases a; exact ⟨_,rfl,r⟩

private theorem Tail.next {p op len} (r : Tail lsr s z N j) (pc : s.pc = p)
    (f : fixed p = some (op,len))
    (same : (BootSerialReturn.exec lsr op len s).reads = s.reads := by rfl) :
    Tail lsr (BootSerialReturn.exec lsr op len s) z N (j+1) := by
  obtain ⟨_,a,b,h⟩ := r
  obtain ⟨_,eq,c⟩ := peel a b pc f
  exact ⟨_,c,b,by rw [same]; omega⟩

private theorem polling (r : BootSerialReturn.Run lsr fixed s z n) (endpc : z.pc = outer.ra)
    (cost : n+j+3*s.reads = N)
    (pc : s.pc = 0x101037) :
    ∃ t, Tail lsr t z N j ∧ t.pc = 0x10103c ∧ Keep s.x t.x ∧ t.x.r 6 = s.x.r 6 ∧
      t.x.r 7 = s.x.r 7 := by
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    obtain ⟨a,ha,ra⟩ := peel r endpc pc (show fixed 0x101037 = some (.inAlDx,1) by decide)
    obtain ⟨b,hb,rb⟩ := peel ra endpc (show (BootSerialReturn.exec lsr .inAlDx 1 s).pc = 0x101038 from
      congrArg (· + 1) pc) (show fixed 0x101038 = some (.testAl 32,2) by decide)
    let u := BootSerialReturn.exec lsr (.testAl 32) 2 (BootSerialReturn.exec lsr .inAlDx 1 s)
    obtain ⟨c,hc,rc⟩ := peel rb endpc (show u.pc = 0x10103a from congrArg (· + 1 + 2) pc)
      (show fixed 0x10103a = some (.jz (-5),2) by decide)
    let v := BootSerialReturn.exec lsr (.jz (-5)) 2 u
    have kp : Keep s.x v.x := keep_al _ _ _ _
    have si : v.x.r 6 = s.x.r 6 := rfl
    have di : v.x.r 7 = s.x.r 7 := rfl
    have eq : c+j+3*v.reads = N := by change c+j+3*(s.reads+1) = N; omega
    by_cases h : u.x.zf = true
    · have p : v.pc = 0x101037 := by
        change (if u.x.zf then jump (u.pc+2) (-5) else _) = _
        rw [ite_eq_left h,show u.pc = 0x10103a from congrArg (· + 1 + 2) pc]; rfl
      obtain ⟨t,a',b',k',si',di'⟩ := ih c (by omega) rc eq p
      exact ⟨t,a',b',kp.trans k',si'.trans si,di'.trans di⟩
    · refine ⟨v,⟨_,rc,endpc,eq⟩,?_,kp,si,di⟩
      change (if u.x.zf then _ else u.pc+2) = _
      rw [ite_eq_right h]; exact congrArg (· + 1 + 2 + 2) pc

private theorem emit (r : Tail lsr s z N j) (pc : s.pc = 0x101031) :
    ∃ t, Tail lsr t z N (j+6) ∧ t.pc = s.x.m.mem (s.x.r RSP) ∧ Ret s.x t.x ∧
      t.x.r 6 = s.x.r 6 ∧ t.x.r 7 = s.x.r 7 := by
  let a := BootSerialReturn.exec lsr .movAhAl 2 s
  have ra := r.next pc (show fixed 0x101031 = some (.movAhAl,2) by decide)
  let b := BootSerialReturn.exec lsr (.movDx 0x3fd) 4 a
  obtain ⟨_,rb,e,cost⟩ := ra.next (show a.pc = 0x101033 from congrArg (· + 2) pc)
    (show fixed 0x101033 = some (.movDx 0x3fd,4) by decide)
  obtain ⟨u,ru,pu,ku,si,di⟩ := polling rb e cost (show b.pc = 0x101037 from congrArg (· + 2 + 4) pc)
  let c := BootSerialReturn.exec lsr .movAlAh 2 u
  have rc := ru.next pu (show fixed 0x10103c = some (.movAlAh,2) by decide)
  let d := BootSerialReturn.exec lsr (.movDx 0x3f8) 4 c
  have rd := rc.next (show c.pc = 0x10103e from congrArg (· + 2) pu)
    (show fixed 0x10103e = some (.movDx 0x3f8,4) by decide)
  let v := BootSerialReturn.exec lsr .outDxAl 1 d
  have rv := rd.next (show d.pc = 0x101042 from congrArg (· + 2 + 4) pu)
    (show fixed 0x101042 = some (.outDxAl,1) by decide)
  have rt := rv.next (show v.pc = 0x101043 from congrArg (· + 2 + 4 + 1) pu)
    (show fixed 0x101043 = some (.ret,1) by decide)
  have ka : Keep s.x a.x := keep_set _ _ (by decide) (by decide) (by decide)
  have kb : Keep a.x b.x := keep_set _ _ (by decide) (by decide) (by decide)
  have kc : Keep u.x c.x := keep_set _ _ (by decide) (by decide) (by decide)
  have kd : Keep c.x d.x := keep_set _ _ (by decide) (by decide) (by decide)
  have k := ka.trans (kb.trans (ku.trans (kc.trans kd)))
  refine ⟨_,rt,?_,?_,si,di⟩
  · change d.x.m.mem (d.x.r RSP) = _; rw [k.mem,k.sp]
  · change Ret _ (d.x.set RSP (d.x.r RSP + 8))
    exact ⟨k.mem,k.stable.trans ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,k.df,k.job,k.rcx,by simp [k.sp]⟩

private def BodyCost (i : Bool) (k p : Nat) (preserve : Bool) (cost : Nat → Nat) :=
  ∀ ⦃lsr s z N j⦄, Tail lsr s z N j → s.pc = p → Level s.x i k →
    ∃ t, Tail lsr t z N (j + cost (s.x.r 0)) ∧ t.pc = s.x.m.mem (s.x.r RSP) ∧ BRet i s.x t.x ∧
      t.x.r 6 = s.x.r 6 ∧ (preserve → t.x.r 1 = s.x.r 1 ∧ t.x.r 7 = s.x.r 7)

private theorem put : BodyCost i k 0x101031 true (fun _ => 6) := by
  intro lsr s z N j r p _
  obtain ⟨t,a,b,c,d,e⟩ := emit r p
  exact ⟨t,a,b,c.bret,d,fun _ => ⟨c.rcx,e⟩⟩

private theorem callRegs {x : XSt} (l : Level x i k) (hk : k < 3) (ra : Nat) :
    let t := BootCallSite.call x ra
    (∀ q, q ≠ RSP → t.r q = x.r q) ∧ t.df = x.df := by
  have addr : x.r RSP - 8 = word i k := by have := (bounds i hk).2.1; have := l.sp; omega
  have hit : Low.Hit (x.set 0 ra).m ((x.set 0 ra).r RSP - 8) true := by
    change Low.Hit x.m (x.r RSP - 8) true
    rw [addr]; exact byte_hit hk (l.hits true) 0 (by decide)
  have reg := Low.pushSlot (r := 0) (by decide) hit
  have df := exec1_df (.push 0) (x.set 0 ra)
  unfold BootCallSite.call
  generalize exec1 (.push 0) (x.set 0 ra) = u at reg df ⊢
  refine ⟨?_,df⟩
  intro q hq
  by_cases zero : q = 0 <;> simp [reg.2.1 q hq,zero]

private theorem protectedMem {x y v : XSt} {site : Site} (a : Push x y i k site) (br : BRet i y v) :
    ∀ b, b < word i 2 ∨ x.r RSP ≤ b → v.m.mem b = x.m.mem b := by
  intro b hb
  have lt : y.r RSP + 8 = x.r RSP := a.pop
  have lo : word i 2 ≤ y.r RSP := by
    have := a.depth
    rw [a.sp]; unfold BootSerialAccess.word; omega
  rw [br.rest b (by omega),a.store,← a.sp,X86.upd,ite_eq_right (by omega)]

private theorem invoke {p q d preserve out} (r : Tail lsr s z N j) (pc : s.pc = q)
    (f : fixed q = some (.call d,5)) (l : Level s.x i k) (hk : k < 3)
    (body : BodyCost i (k+1) p preserve out) (dest : jump (q+5) d = p) :
    ∃ t, Tail lsr t z N (j+1+out (s.x.r 0)) ∧ t.pc = q+5 ∧ Eff i s.x t.x ∧ t.x.r 6 = s.x.r 6 ∧
      (preserve → t.x.r 1 = s.x.r 1 ∧ t.x.r 7 = s.x.r 7) := by
  let u := BootSerialReturn.exec lsr (.call d) 5 s
  have a := push l hk ⟨0,0,s.pc+5⟩
  have rg := callRegs l hk (s.pc+5)
  have pu : u.pc = p := (congrArg (fun x => jump (x+5) d) pc).trans dest
  obtain ⟨t,rt,pt,br,si,pr⟩ := body (r.next pc f) pu a.next
  have value : u.x.r 0 = s.x.r 0 := rg.1 0 (by decide)
  change Tail lsr t z N (j+1+out (u.x.r 0)) at rt
  rw [value] at rt
  refine ⟨t,rt,?_,⟨?_,?_,?_,a.stable.trans br.stable,?_⟩,si.trans (rg.1 6 (by decide)),?_⟩
  · exact pt.trans (a.readback.trans (congrArg (· + 5) pc))
  · exact br.sp.trans a.pop
  · exact br.job.trans (rg.1 3 (by decide))
  · exact br.df.trans rg.2
  · exact protectedMem a br
  · intro h
    exact ⟨(pr h).1.trans (rg.1 1 (by decide)),(pr h).2.trans (rg.1 7 (by decide))⟩

private def extra (d : Nat) := if d < 10 then 0 else 1

private theorem adjust (r : Tail lsr s z N j) (pc : s.pc = 0x101022)
    (cf : s.x.cf = decide (al s.x < 10)) :
    ∃ t, Tail lsr t z N (j+2+extra (al s.x)) ∧ t.pc = 0x101028 ∧ Keep s.x t.x ∧
      t.x.r 6 = s.x.r 6 ∧ t.x.r 7 = s.x.r 7 := by
  let a := BootSerialReturn.exec lsr (.jb 2) 2 s
  have ra := r.next pc (show fixed 0x101022 = some (.jb 2,2) by decide)
  have add : fixed 0x101026 = some (.addAl 48,2) := by decide
  by_cases h : al s.x < 10
  · have pa : a.pc = 0x101026 := by simp [a,BootSerialReturn.exec,pc,cf,h,jump]
    rw [extra,ite_eq_left h]
    exact ⟨_,ra.next pa add,congrArg (· + 2) pa,keep_al _ _ _ _,rfl,rfl⟩
  · have pa : a.pc = 0x101024 := by simp [a,BootSerialReturn.exec,pc,cf,h]
    let b := BootSerialReturn.exec lsr (.addAl 39) 2 a
    have rb := ra.next pa (show fixed 0x101024 = some (.addAl 39,2) by decide)
    have pb : b.pc = 0x101026 := congrArg (· + 2) pa
    have kb : Keep s.x b.x := keep_al _ _ _ _
    rw [extra,ite_eq_right h]
    exact ⟨_,rb.next pb add,congrArg (· + 2) pb,kb.trans (keep_al _ _ _ _),rfl,rfl⟩

private def asWord (v : Nat) := BitVec.ofNat 64 v

private theorem lowNibble (x : XSt) (v : Nat) (h : x.r 0 = v % 2^32) :
    al (setAl x (al x &&& 15)) = v % 16 := by
  rw [al_setAl,show 15 = 2^4-1 by decide,Nat.and_two_pow_sub_one_eq_mod,al,h]
  omega

private theorem prepare (r : Tail lsr s z N j) (pc : s.pc = 0x101018) :
    let next := (asWord (s.x.r 7)).rotateLeft 4
    ∃ t, Tail lsr t z N (j+6+extra (next.toNat % 16)) ∧ t.pc = 0x101028 ∧ Keep s.x t.x ∧
      t.x.r 6 = s.x.r 6 ∧ t.x.r 7 = next.toNat := by
  let a := BootSerialReturn.exec lsr (.rolRdi 4) 4 s
  have ra := r.next pc (show fixed 0x101018 = some (.rolRdi 4,4) by decide)
  let b := BootSerialReturn.exec lsr .movEaxEdi 2 a
  have rb := ra.next (show a.pc = 0x10101c from congrArg (· + 4) pc)
    (show fixed 0x10101c = some (.movEaxEdi,2) by decide)
  let c := BootSerialReturn.exec lsr (.andAl 15) 2 b
  have rc := rb.next (show b.pc = 0x10101e from congrArg (· + 4 + 2) pc)
    (show fixed 0x10101e = some (.andAl 15,2) by decide)
  let d := BootSerialReturn.exec lsr (.cmpAl 10) 2 c
  have rd := rc.next (show c.pc = 0x101020 from congrArg (· + 4 + 2 + 2) pc)
    (show fixed 0x101020 = some (.cmpAl 10,2) by decide)
  have ka : Keep s.x a.x := keep_set _ _ (by decide) (by decide) (by decide)
  have kb : Keep a.x b.x := keep_set _ _ (by decide) (by decide) (by decide)
  have kc : Keep b.x c.x := keep_al _ _ _ _
  have kd : Keep c.x d.x := keep_flags _ _ _
  have rol : a.x.r 7 = ((asWord (s.x.r 7)).rotateLeft 4).toNat := by
    rw [BitVec.toNat_rotateLeft_eq_add]; rfl
  have val : al d.x = a.x.r 7 % 16 := lowNibble b.x (a.x.r 7) rfl
  obtain ⟨t,rt,pt,kt,si,di⟩ := adjust rd (show d.pc = 0x101022 from
    congrArg (· + 4 + 2 + 2 + 2) pc) rfl
  rw [val,rol] at rt
  exact ⟨t,rt,pt,ka.trans (kb.trans (kc.trans (kd.trans kt))),si,di.trans rol⟩

private theorem oneDigit (r : Tail lsr s z N j) (pc : s.pc = 0x101018) (l : Level s.x i 2)
    (cx : s.x.r 1 = n+1) (lt : n+1 < 2^64) :
    let next := (asWord (s.x.r 7)).rotateLeft 4
    ∃ t, Tail lsr t z N (j+6+extra (next.toNat % 16)+8) ∧ t.pc = (if n = 0 then 0x10102f else 0x101018) ∧ Eff i s.x t.x ∧
      t.x.r 6 = s.x.r 6 ∧ t.x.r 7 = next.toNat ∧ t.x.r 1 = n := by
  obtain ⟨a,ra,pa,ka,si,di⟩ := prepare r pc
  obtain ⟨b,rb,pb,eb,si',pr⟩ := invoke ra pa (show fixed 0x101028 = some (.call 4,5) by decide)
    (ka.eff.level l) (by decide) put (by decide)
  have rc := rb.next pb (show fixed (0x101028+5) = some (.loop (-23),2) by decide)
  have dec : (b.x.r 1 + 2^64 - 1) % 2^64 = n := by
    rw [(pr rfl).1,ka.rcx,cx,show n+1 + 2^64 - 1 = n + 2^64 by omega,
      Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  let c := BootSerialReturn.exec lsr (.loop (-23)) 2 b
  have xc : c.x = b.x.set 1 n := by
    change b.x.set 1 ((b.x.r 1 + 2^64 - 1) % 2^64) = _
    rw [dec]
  have ec : Eff i b.x c.x := by rw [xc]; exact eff_set _ _ (by decide) (by decide)
  refine ⟨c,rc,?_,(ka.eff.trans eb).trans ec,?_,?_,?_⟩
  · simp only [c,BootSerialReturn.exec,pb,dec]; rfl
  · rw [xc]; exact si'.trans si
  · rw [xc]; exact (pr rfl).2.trans di
  · rw [xc]; simp

private def digits : Nat → BitVec 64 → Nat
  | 0, _ => 7
  | n+1, v =>
    let w := v.rotateLeft 4
    6 + extra (w.toNat % 16) + 8 + digits n w

private theorem loopOutput (n : Nat) (lt : n < 2^64) (r : Tail lsr s z N j)
    (pc : s.pc = if n = 0 then 0x10102f else 0x101018) (l : Level s.x i 2) (cx : s.x.r 1 = n) :
    ∃ t, Tail lsr t z N (j+digits n (asWord (s.x.r 7))) ∧ t.pc = s.x.m.mem (s.x.r RSP) ∧ BRet i s.x t.x ∧ t.x.r 6 = s.x.r 6 := by
  induction n generalizing s j with
  | zero =>
    change s.pc = 0x10102f at pc
    have ra := r.next pc (show fixed 0x10102f = some (.movAl 32,2) by decide)
    obtain ⟨t,rt,pt,br,si,_⟩ := emit ra (congrArg (· + 2) pc)
    have ka : Keep s.x (setAl s.x 32) := keep_set _ _ (by decide) (by decide) (by decide)
    exact ⟨t,rt,pt,ka.eff.ret br.bret,si⟩
  | succ n ih =>
    obtain ⟨a,ra,pa,ea,si,di,ca⟩ := oneDigit r pc l cx lt
    obtain ⟨t,rt,pt,br,si'⟩ := ih (by omega) ra pa (ea.level l) ca
    refine ⟨t,?_,?_,ea.ret br,si'.trans si⟩
    · simp only [di,asWord,BitVec.ofNat_toNat,digits,Nat.add_assoc] at rt ⊢
      exact rt
    · rw [pt,ea.sp,ea.rest _ (.inr (Nat.le_refl _))]

private def fieldCost (v : Nat) := 2 + digits 16 (asWord v)

private theorem fieldOutput : BodyCost i 2 0x101010 false fieldCost := by
  intro lsr s z N j r pc l
  let a := BootSerialReturn.exec lsr .movRdiRax 3 s
  have ra := r.next pc (show fixed 0x101010 = some (.movRdiRax,3) by decide)
  let b := BootSerialReturn.exec lsr (.movEcx 16) 5 a
  have rb := ra.next (show a.pc = 0x101013 from congrArg (· + 3) pc)
    (show fixed 0x101013 = some (.movEcx 16,5) by decide)
  have ea : Eff i s.x a.x := eff_set _ _ (by decide) (by decide)
  have eb : Eff i s.x b.x := ea.trans (eff_set _ _ (by decide) (by decide))
  obtain ⟨t,rt,pt,br,si⟩ := loopOutput 16 (by decide) rb (congrArg (· + 3 + 5) pc)
    (eb.level l) rfl
  unfold fieldCost
  rw [← Nat.add_assoc]
  exact ⟨t,rt,pt,eb.ret br,si,fun h => absurd h (by decide)⟩

private theorem loadField {p base off len d} (r : Tail lsr s z N j) (pc : s.pc = p)
    (l : Level s.x i 1) (f : fixed p = some (.movRaxMem base off,len))
    (g : fixed (p+len) = some (.call d,5)) (dest : jump (p+len+5) d = 0x101010) :
    ∃ t, Tail lsr t z N (j+2+fieldCost (s.x.m.mem (s.x.r base + off))) ∧ t.pc = p+len+5 ∧ Eff i s.x t.x ∧ t.x.r 6 = s.x.r 6 := by
  let a := BootSerialReturn.exec lsr (.movRaxMem base off) len s
  have ea : Eff i s.x a.x := eff_set _ _ (by decide) (by decide)
  obtain ⟨t,rt,pt,et,si,_⟩ := invoke (r.next pc f) (congrArg (· + len) pc) g
    (ea.level l) (by decide) fieldOutput dest
  exact ⟨t,rt,pt,ea.trans et,si⟩

private theorem finish (r : Tail lsr s z N j) (pc : s.pc = outer.ra) : N = j + 3*z.reads := by
  obtain ⟨_,run,_,cost⟩ := r
  cases run with
  | refl => simpa using cost.symm
  | step f _ => rw [pc,show fixed outer.ra = none by decide] at f; contradiction

private theorem newline (r : Tail lsr s z N j) (pc : s.pc = 0x1003e6) (l : Level s.x i 1)
    (ret : s.x.m.mem (s.x.r RSP) = outer.ra) :
    N = j+9 + 3*z.reads := by
  let a := BootSerialReturn.exec lsr (.movAl 10) 2 s
  have ea : Eff i s.x a.x := eff_set _ _ (by decide) (by decide)
  have ra := r.next pc (show fixed 0x1003e6 = some (.movAl 10,2) by decide)
  obtain ⟨t,rt,pt,et,_,_⟩ := invoke ra (show a.pc = 0x1003e8 from congrArg (· + 2) pc)
    (show fixed 0x1003e8 = some (.call 0xc44,5) by decide) (ea.level l) (by decide) put (by decide)
  have e := ea.trans et
  have ret' : t.x.m.mem (t.x.r RSP) = outer.ra := by rw [e.sp,e.rest _ (.inr (Nat.le_refl _)),ret]
  have rz := rt.next pt (show fixed (0x1003e8+5) = some (.ret,1) by decide)
  exact finish rz ret'

private theorem row (r : Tail lsr s z N 0) (pc : s.pc = 0x1003cc) (l : Level s.x i 1)
    (ret : s.x.m.mem (s.x.r RSP) = outer.ra) (lo : s.x.r 6 + 8 < word i 2) :
    N = 2 + fieldCost (s.x.m.mem (s.x.r 3 + 32)) + 2 + fieldCost (s.x.m.mem (s.x.r 6)) +
      2 + fieldCost (s.x.m.mem (s.x.r 6 + 8)) + 9 + 3*z.reads := by
  obtain ⟨a,ra,pa,ea,sa⟩ := loadField r pc l
    (show fixed 0x1003cc = some (.movRaxMem 3 32,4) by decide)
    (show fixed (0x1003cc+4) = some (.call 0xc3b,5) by decide) (by decide)
  obtain ⟨b,rb,pb,eb,sb⟩ := loadField ra pa (ea.level l)
    (show fixed 0x1003d5 = some (.movRaxMem 6 0,3) by decide)
    (show fixed (0x1003d5+3) = some (.call 0xc33,5) by decide) (by decide)
  have e := ea.trans eb
  obtain ⟨c,rc,pc',ec,_⟩ := loadField rb pb (e.level l)
    (show fixed 0x1003dd = some (.movRaxMem 6 8,4) by decide)
    (show fixed (0x1003dd+4) = some (.call 0xc2a,5) by decide) (by decide)
  have e' := e.trans ec
  have ret' : c.x.m.mem (c.x.r RSP) = outer.ra := by rw [e'.sp,e'.rest _ (.inr (Nat.le_refl _)),ret]
  have cost := newline rc pc' (e'.level l) ret'
  rw [sb,sa,Nat.add_zero,ea.rest _ (.inl (by omega)),e.rest _ (.inl lo)] at cost
  exact cost

open BootTraceSample

private def frameCost (f : Receipt.Frame) :=
  2 + (2 + digits 16 f.slot) + 2 + (2 + digits 16 f.ok) + 2 + (2 + digits 16 f.value) + 9

private theorem serialCost {x : XSt} {b : ByteArray} (cert : Receipt.accept b) (h : Incoming x i)
    (md : Metadata x i b)
    (run : BootSerialReturn.Run lsr (code b) (start x (x.m.mem (token i + 24))) t n)
    (pc : t.pc = outer.ra) :
    n = frameCost (sample x outer.ra) + 3*t.reads := by
  rw [code_eq cert] at run
  let ptr := x.m.mem (token i + 24)
  have l := trace_push h
  have layout' := layout h outer.ra
  have lo : ptr + 8 < word i 2 := by
    unfold ptr; rw [(metadata_eq cert md).1]; cases i <;> decide
  have startEq : start x ptr = ⟨(entry x outer.ra).set 6 ptr,0x1003cc,0,[]⟩ := rfl
  rw [startEq] at run
  unfold sample
  generalize entry x outer.ra = y at l layout' run ⊢
  let a : S := ⟨y.set 6 ptr,0x1003cc,0,[]⟩
  have level : Level a.x i 1 := (eff_set y (q := 6) ptr (by decide) (by decide)).level l.next
  have w := row (s := a) (z := t) (lsr := lsr) (N := n) ⟨n,run,pc,rfl⟩ rfl level l.readback lo
  have eq : y.m.mem (y.r 3 + 24) = ptr := by
    rw [layout'.job,layout'.below _ (by cases i <;> decide)]
  dsimp only
  rw [eq]; exact w

open Backend.X64ShippedAccept Backend.X64StagedRun Backend.X64StagedPolicy
open ServicePlatformQueue

variable {x : XSt} {B : Nat}

private theorem matchLane (l : ServiceRun.Lane staged i B lsr)
    (a : ServicePlatformExitSample.Sample x i)
    (r : BootSerialReturn.Run lsr (code staged) (start x (x.m.mem (token i+24))) t n)
    (pc : t.pc = outer.ra) (reads : t.reads = l.t.reads) : n = l.m := by
  have cert := (ServiceCertificate.gate (ServicePolicy.admission_iff.mp
    (ServiceCapstone.accepted admission).1).1).2
  exact (serialCost cert a.incoming a.metadata r pc).trans (by
    have h := serialCost cert l.incoming l.metadata l.serial l.pc
    rw [a.answer,reads,← (l.guest.effect admission staged_exit).2 outer.ra]
    exact h.symm)

theorem compare (p : ServiceRun.Pair staged B lsr) (w : Within B lsr)
    (a : ServicePlatformExitSample.Sample x)
    (r : BootSerialReturn.Run lsr (code staged) (start x (x.m.mem (BootPair.token false+24))) t n)
    (pc : t.pc = BootSerialAccess.outer.ra) : n = p.a.m :=
  matchLane p.a a r pc (ServicePlatformExitCursor.compare p w a r pc).2.2.2

theorem compareB (p : ServiceRun.Pair staged B lsr) (w : Within B lsr)
    (a : ServicePlatformExitSample.Sample x true)
    (r : BootSerialReturn.Run (fun j => lsr (p.a.t.reads+j)) (code staged) (start x (x.m.mem (BootPair.token true+24))) t n)
    (pc : t.pc = BootSerialAccess.outer.ra) : n = p.d.m :=
  matchLane p.d a r pc (ServicePlatformExitCursor.compareB p w a r pc).2.2.2

theorem price (p : ServiceRun.Pair staged B lsr) :
    p.a.m = 715 + 3*p.a.t.reads ∧ p.d.m = 716 + 3*p.d.t.reads := by
  have cert := (ServiceCertificate.gate (ServicePolicy.admission_iff.mp
    (ServiceCapstone.accepted admission).1).1).2
  constructor
  · rw [serialCost cert p.a.incoming p.a.metadata p.a.serial p.a.pc,
      (p.a.guest.effect admission staged_exit).2 outer.ra,
      show ServiceHandoff.jobId false = .a from rfl, staged_answers.1]
    exact congrArg (· + 3*p.a.t.reads) (by decide)
  · rw [serialCost cert p.d.incoming p.d.metadata p.d.serial p.d.pc,
      (p.d.guest.effect admission staged_exit).2 outer.ra,
      show ServiceHandoff.jobId true = .b from rfl, staged_answers.2]
    exact congrArg (· + 3*p.d.t.reads) (by decide)

#print axioms price
#print axioms FormLang.Architecture.ServicePlatformFinalClock.compare
#print axioms compareB
end FormLang.Architecture.ServicePlatformFinalClock
