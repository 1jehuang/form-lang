import FormLang.Architecture.ServiceRun
import FormLang.Architecture.ServicePlatformPortOrder

/-! Serial output of a completed service run. Inverting the actual run lets
us use its remaining length for polling termination, without assuming THRE
latency or constructing a second execution. -/
namespace FormLang.Architecture.ServicePortLog
open Backend.X64 Backend.X64.Dispatch BootPair BootWrapped BootInterrupt BootSerialAccess
open BootSerialReturn
open ServicePlatformPortOrder (Ordered)

variable {lsr : Nat → Nat} {s t z : S} {i : Bool} {k n : Nat}

private theorem busy {j : Nat} (miss : ¬ thre (lsr n)) (next : First lsr (n+1) j) :
    First lsr n j := by
  obtain ⟨k,eq,hit,prior⟩ := next
  refine ⟨k+1,by omega,?_,?_⟩
  · rwa [show n+(k+1) = n+1+k by omega]
  · rintro (_ | i) hi
    · exact miss
    · rw [show n+i.succ = n+1+i by omega]; exact prior _ (by omega)

/-- Replaying a compatible monitor on the actual writes recovers the
machine's read cursor. This avoids importing the terminal monitor here. -/
private def Paced (lsr : Nat → Nat) (s : S) : Prop :=
  Ordered lsr s.reads s.log ∧
  ∀ poll : Nat → Option Nat, (∀ n j, First lsr n j → poll n = some j) →
    (writes s.log).foldlM (fun j _ => poll j) 0 = some s.reads

private theorem Paced.advance {b : UInt8} (start : Paced lsr s)
    (output : writes t.log = writes s.log ++ [b]) (read : First lsr s.reads t.reads)
    (order : Ordered lsr t.reads t.log) :
    Paced lsr t := by
  refine ⟨order,?_⟩
  intro poll follows
  rw [output,List.foldlM_append,start.2 poll follows]
  simpa using follows _ _ read

private def Tail (lsr : Nat → Nat) (s z : S) := ∃ n, BootSerialReturn.Run lsr fixed s z n ∧ z.pc = outer.ra

private theorem peel {p op len} (r : BootSerialReturn.Run lsr fixed s z n) (endpc : z.pc = outer.ra)
    (pc : s.pc = p) (f : fixed p = some (op,len)) :
    ∃ m, m < n ∧ BootSerialReturn.Run lsr fixed (BootSerialReturn.exec lsr op len s) z m := by
  cases r with
  | refl => rw [← pc,endpc] at f; have : fixed outer.ra = none := (by decide); simp [this] at f
  | step a r => rw [pc,f] at a; cases a; exact ⟨_,Nat.lt_succ_self _,r⟩

private theorem Tail.next {p op len} (r : Tail lsr s z) (pc : s.pc = p)
    (f : fixed p = some (op,len)) : Tail lsr (BootSerialReturn.exec lsr op len s) z := by
  obtain ⟨_,a,b⟩ := r
  obtain ⟨_,_,c⟩ := peel a b pc f
  exact ⟨_,c,b⟩

private theorem pollCount {j : Nat} (h : First lsr (n+1) j) :
    j - n = (j - (n+1)) + 1 := by
  obtain ⟨k,eq,_⟩ := h
  omega

private theorem polling (r : BootSerialReturn.Run lsr fixed s z n) (endpc : z.pc = outer.ra)
    (pc : s.pc = 0x101037) (dx : s.x.r 2 % 65536 = 0x3fd) :
    ∃ t, Tail lsr t z ∧ t.pc = 0x10103c ∧ Keep s.x t.x ∧ t.x.r 6 = s.x.r 6 ∧
      t.x.r 7 = s.x.r 7 ∧ t.x.r 0 / 256 = s.x.r 0 / 256 ∧ writes t.log = writes s.log ∧
      t.log = s.log ++ List.replicate (t.reads - s.reads) (.rd 0x3fd) ∧
      First lsr s.reads t.reads := by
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
    have ah : v.x.r 0 / 256 = s.x.r 0 / 256 := by
      change (s.x.r 0 / 256 * 256 + lsr s.reads % 256) / 256 = _
      omega
    have wr : writes v.log = writes s.log := by simp [v,u,BootSerialReturn.exec,writes]
    have log : v.log = s.log ++ [.rd 0x3fd] := by
      change s.log ++ [.rd (s.x.r 2 % 65536)] = _
      rw [dx]
    have test : u.x.zf = true ↔ ¬ thre (lsr s.reads) := by
      change decide (al (setAl s.x (lsr s.reads)) &&& 32 = 0) = true ↔ _
      rw [decide_eq_true_eq,thre_iff]
    by_cases h : u.x.zf = true
    · have p : v.pc = 0x101037 := by
        change (if u.x.zf then jump (u.pc+2) (-5) else _) = _
        rw [ite_eq_left h,show u.pc = 0x10103a from congrArg (· + 1 + 2) pc]; rfl
      obtain ⟨t,a',b',k',si',di',ah',w',log',first⟩ := ih c (by omega) rc p dx
      refine ⟨t,a',b',kp.trans k',si'.trans si,di'.trans di,ah'.trans ah,w'.trans wr,
        ?_,busy (test.mp h) first⟩
      rw [log',log,List.append_assoc,pollCount (n := s.reads) (j := t.reads) first,List.replicate_succ]
      rfl
    · have hit : thre (lsr s.reads) := Classical.byContradiction (fun miss => h (test.mpr miss))
      refine ⟨v,⟨_,rc,endpc⟩,?_,kp,si,di,ah,wr,?_,0,rfl,hit,by simp⟩
      · change (if u.x.zf then _ else u.pc+2) = _
        rw [ite_eq_right h]; exact congrArg (· + 1 + 2 + 2) pc
      · rw [show v.reads = s.reads + 1 from rfl,Nat.add_sub_cancel_left]; exact log

private theorem emit (r : Tail lsr s z) (pc : s.pc = 0x101031) :
    ∃ t, Tail lsr t z ∧ t.pc = s.x.m.mem (s.x.r RSP) ∧ Ret s.x t.x ∧
      t.x.r 6 = s.x.r 6 ∧ t.x.r 7 = s.x.r 7 ∧
      writes t.log = writes s.log ++ [UInt8.ofNat (al s.x)] ∧ (Paced lsr s → Paced lsr t) := by
  let a := BootSerialReturn.exec lsr .movAhAl 2 s
  have ra := r.next pc (show fixed 0x101031 = some (.movAhAl,2) by decide)
  let b := BootSerialReturn.exec lsr (.movDx 0x3fd) 4 a
  obtain ⟨_,rb,e⟩ := ra.next (show a.pc = 0x101033 from congrArg (· + 2) pc)
    (show fixed 0x101033 = some (.movDx 0x3fd,4) by decide)
  obtain ⟨u,ru,pu,ku,si,di,ah,wr,log,first⟩ := polling rb e
    (show b.pc = 0x101037 from congrArg (· + 2 + 4) pc) (by simp [BootSerialReturn.exec])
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
  refine ⟨_,rt,?_,?_,si,di,?_⟩
  · change d.x.m.mem (d.x.r RSP) = _; rw [k.mem,k.sp]
  · change Ret _ (d.x.set RSP (d.x.r RSP + 8))
    exact ⟨k.mem,k.stable.trans ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,k.df,k.job,k.rcx,by simp [k.sp]⟩
  · have dx : d.x.r 2 % 65536 = 0x3f8 := by simp [d,BootSerialReturn.exec]
    have val : al d.x = al s.x := by
      change al (setAl u.x (u.x.r 0 / 256 % 256)) = _
      rw [al_setAl,ah]
      change (s.x.r 0 / 65536 * 65536 + al s.x * 256 + al s.x) / 256 % 256 % 256 = _
      have small : al s.x < 256 := Nat.mod_lt _ (by decide)
      generalize s.x.r 0 / 65536 = q
      rw [show (q * 65536 + al s.x * 256 + al s.x) / 256 = q * 256 + al s.x by omega]
      rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt small]
    have events : v.log = s.log ++ List.replicate (v.reads - s.reads) (.rd 0x3fd) ++
        [.wr 0x3f8 (al s.x)] := by
      change u.log ++ [.wr (d.x.r 2 % 65536) (al d.x)] = _
      rw [dx,val,log]; rfl
    have small : al s.x < 256 := Nat.mod_lt _ (by decide)
    suffices out : writes v.log = writes s.log ++ [UInt8.ofNat (al s.x)] from
      ⟨out,fun a => a.advance out first (ServicePlatformPortOrder.advance (s := s) (t := v)
        a.1 first small events)⟩
    change writes (u.log ++ [.wr (d.x.r 2 % 65536) (al d.x)]) = _
    change writes u.log = writes s.log at wr
    rw [dx,val,← wr]; simp [writes]

private def Prints (i : Bool) (k p : Nat) (preserve : Bool) (out : Nat → Receipt.Bytes) :=
  ∀ ⦃lsr s z⦄, Tail lsr s z → s.pc = p → Level s.x i k →
    ∃ t, Tail lsr t z ∧ t.pc = s.x.m.mem (s.x.r RSP) ∧ BRet i s.x t.x ∧
      t.x.r 6 = s.x.r 6 ∧ (preserve → t.x.r 1 = s.x.r 1 ∧ t.x.r 7 = s.x.r 7) ∧
      writes t.log = writes s.log ++ out (s.x.r 0) ∧ (Paced lsr s → Paced lsr t)

private theorem put : Prints i k 0x101031 true (fun x => [UInt8.ofNat (x % 256)]) := by
  intro lsr s z r p _
  obtain ⟨t,a,b,c,d,e,f⟩ := emit r p
  exact ⟨t,a,b,c.bret,d,fun _ => ⟨c.rcx,e⟩,f⟩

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

private theorem invoke {p q d preserve out} (r : Tail lsr s z) (pc : s.pc = q)
    (f : fixed q = some (.call d,5)) (l : Level s.x i k) (hk : k < 3)
    (body : Prints i (k+1) p preserve out) (dest : jump (q+5) d = p) :
    ∃ t, Tail lsr t z ∧ t.pc = q+5 ∧ Eff i s.x t.x ∧ t.x.r 6 = s.x.r 6 ∧
      (preserve → t.x.r 1 = s.x.r 1 ∧ t.x.r 7 = s.x.r 7) ∧
      writes t.log = writes s.log ++ out (s.x.r 0) ∧ (Paced lsr s → Paced lsr t) := by
  let u := BootSerialReturn.exec lsr (.call d) 5 s
  have a := push l hk ⟨0,0,s.pc+5⟩
  have rg := callRegs l hk (s.pc+5)
  have pu : u.pc = p := (congrArg (fun x => jump (x+5) d) pc).trans dest
  obtain ⟨t,rt,pt,br,si,pr,wr,read⟩ := body (r.next pc f) pu a.next
  have value : u.x.r 0 = s.x.r 0 := rg.1 0 (by decide)
  change writes t.log = writes s.log ++ out (u.x.r 0) at wr
  rw [value] at wr
  refine ⟨t,rt,?_,⟨?_,?_,?_,a.stable.trans br.stable,?_⟩,si.trans (rg.1 6 (by decide)),?_,wr,read⟩
  · exact pt.trans (a.readback.trans (congrArg (· + 5) pc))
  · exact br.sp.trans a.pop
  · exact br.job.trans (rg.1 3 (by decide))
  · exact br.df.trans rg.2
  · exact protectedMem a br
  · intro h
    exact ⟨(pr h).1.trans (rg.1 1 (by decide)),(pr h).2.trans (rg.1 7 (by decide))⟩

private def encoded (d : Nat) := (if d < 10 then d else d + 39) + 48

private theorem adjust (r : Tail lsr s z) (pc : s.pc = 0x101022)
    (small : al s.x < 16) (cf : s.x.cf = decide (al s.x < 10)) :
    ∃ t, Tail lsr t z ∧ t.pc = 0x101028 ∧ Keep s.x t.x ∧ t.x.r 6 = s.x.r 6 ∧
      t.x.r 7 = s.x.r 7 ∧ t.log = s.log ∧ t.reads = s.reads ∧ al t.x = encoded (al s.x) := by
  let a := BootSerialReturn.exec lsr (.jb 2) 2 s
  have ra := r.next pc (show fixed 0x101022 = some (.jb 2,2) by decide)
  have add : fixed 0x101026 = some (.addAl 48,2) := by decide
  by_cases h : al s.x < 10
  · have pa : a.pc = 0x101026 := by simp [a,BootSerialReturn.exec,pc,cf,h,jump]
    refine ⟨_,ra.next pa add,congrArg (· + 2) pa,keep_al _ _ _ _,rfl,rfl,rfl,rfl,?_⟩
    change al (setAl s.x ((al s.x + 48) % 256)) = _
    rw [al_setAl,encoded,ite_eq_left h]; omega
  · have pa : a.pc = 0x101024 := by simp [a,BootSerialReturn.exec,pc,cf,h]
    let b := BootSerialReturn.exec lsr (.addAl 39) 2 a
    have rb := ra.next pa (show fixed 0x101024 = some (.addAl 39,2) by decide)
    have pb : b.pc = 0x101026 := congrArg (· + 2) pa
    have kb : Keep s.x b.x := keep_al _ _ _ _
    refine ⟨_,rb.next pb add,congrArg (· + 2) pb,kb.trans (keep_al _ _ _ _),rfl,rfl,rfl,rfl,?_⟩
    have eb : al b.x = al s.x + 39 := by
      change al (setAl s.x ((al s.x + 39) % 256)) = _
      rw [al_setAl]; omega
    change al (setAl b.x ((al b.x + 48) % 256)) = _
    rw [al_setAl,eb,encoded,ite_eq_right h]; omega

private def asWord (v : Nat) := BitVec.ofNat 64 v

private theorem lowNibble (x : XSt) (v : Nat) (h : x.r 0 = v % 2^32) :
    al (setAl x (al x &&& 15)) = v % 16 := by
  rw [al_setAl,show 15 = 2^4-1 by decide,Nat.and_two_pow_sub_one_eq_mod,al,h]
  omega

private theorem prepare (r : Tail lsr s z) (pc : s.pc = 0x101018) :
    let next := (asWord (s.x.r 7)).rotateLeft 4
    ∃ t, Tail lsr t z ∧ t.pc = 0x101028 ∧ Keep s.x t.x ∧ t.x.r 6 = s.x.r 6 ∧
      t.x.r 7 = next.toNat ∧ t.log = s.log ∧ t.reads = s.reads ∧ al t.x = encoded (next.toNat % 16) := by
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
  obtain ⟨t,rt,pt,kt,si,di,lg,rd',al'⟩ := adjust rd (show d.pc = 0x101022 from
    congrArg (· + 4 + 2 + 2 + 2) pc) (by rw [val]; exact Nat.mod_lt _ (by decide)) rfl
  rw [val,rol] at al'
  exact ⟨t,rt,pt,ka.trans (kb.trans (kc.trans (kd.trans kt))),si,di.trans rol,lg,rd',al'⟩

private theorem oneDigit (r : Tail lsr s z) (pc : s.pc = 0x101018) (l : Level s.x i 2)
    (cx : s.x.r 1 = n+1) (lt : n+1 < 2^64) :
    let next := (asWord (s.x.r 7)).rotateLeft 4
    ∃ t, Tail lsr t z ∧ t.pc = (if n = 0 then 0x10102f else 0x101018) ∧ Eff i s.x t.x ∧
      t.x.r 6 = s.x.r 6 ∧ t.x.r 7 = next.toNat ∧ t.x.r 1 = n ∧
      writes t.log = writes s.log ++ [UInt8.ofNat (encoded (next.toNat % 16))] ∧
      (Paced lsr s → Paced lsr t) := by
  obtain ⟨a,ra,pa,ka,si,di,lg,rd,val⟩ := prepare r pc
  obtain ⟨b,rb,pb,eb,si',pr,wr,read⟩ := invoke ra pa (show fixed 0x101028 = some (.call 4,5) by decide)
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
  refine ⟨c,rc,?_,(ka.eff.trans eb).trans ec,?_,?_,?_,?_,?_⟩
  · simp only [c,BootSerialReturn.exec,pb,dec]; rfl
  · rw [xc]; exact si'.trans si
  · rw [xc]; exact (pr rfl).2.trans di
  · rw [xc]; simp
  · change writes b.log = _
    change writes b.log = writes a.log ++ [UInt8.ofNat (al a.x)] at wr
    rw [wr,lg,val]
  · intro before
    apply read
    simpa only [Paced,lg,rd] using before

private theorem loopOutput (n : Nat) (lt : n < 2^64) (r : Tail lsr s z)
    (pc : s.pc = if n = 0 then 0x10102f else 0x101018) (l : Level s.x i 2) (cx : s.x.r 1 = n) :
    ∃ t, Tail lsr t z ∧ t.pc = s.x.m.mem (s.x.r RSP) ∧ BRet i s.x t.x ∧ t.x.r 6 = s.x.r 6 ∧
      writes t.log = writes s.log ++ Receipt.hexLoop n (asWord (s.x.r 7)) ∧
      (Paced lsr s → Paced lsr t) := by
  induction n generalizing s with
  | zero =>
    change s.pc = 0x10102f at pc
    have ra := r.next pc (show fixed 0x10102f = some (.movAl 32,2) by decide)
    obtain ⟨t,rt,pt,br,si,_,wr,read⟩ := emit ra (congrArg (· + 2) pc)
    have ka : Keep s.x (setAl s.x 32) := keep_set _ _ (by decide) (by decide) (by decide)
    refine ⟨t,rt,pt,ka.eff.ret br.bret,si,?_,read⟩
    change writes t.log = writes s.log ++ [UInt8.ofNat (al (setAl s.x 32))] at wr
    rw [al_setAl] at wr; exact wr
  | succ n ih =>
    obtain ⟨a,ra,pa,ea,si,di,ca,wr,read⟩ := oneDigit r pc l cx lt
    obtain ⟨t,rt,pt,br,si',wr',read'⟩ := ih (by omega) ra pa (ea.level l) ca
    refine ⟨t,rt,?_,ea.ret br,si'.trans si,?_,read' ∘ read⟩
    · rw [pt,ea.sp,ea.rest _ (.inr (Nat.le_refl _))]
    · rw [wr',wr,di,List.append_assoc]
      simp only [asWord,BitVec.ofNat_toNat,Receipt.hexLoop]; rfl

private theorem fieldOutput : Prints i 2 0x101010 false
    (fun v => Receipt.field (asWord v).toNat) := by
  intro lsr s z r pc l
  let a := BootSerialReturn.exec lsr .movRdiRax 3 s
  have ra := r.next pc (show fixed 0x101010 = some (.movRdiRax,3) by decide)
  let b := BootSerialReturn.exec lsr (.movEcx 16) 5 a
  have rb := ra.next (show a.pc = 0x101013 from congrArg (· + 3) pc)
    (show fixed 0x101013 = some (.movEcx 16,5) by decide)
  have ea : Eff i s.x a.x := eff_set _ _ (by decide) (by decide)
  have eb : Eff i s.x b.x := ea.trans (eff_set _ _ (by decide) (by decide))
  obtain ⟨t,rt,pt,br,si,wr,read⟩ := loopOutput 16 (by decide) rb (congrArg (· + 3 + 5) pc)
    (eb.level l) rfl
  rw [Receipt.hex_eq] at wr
  exact ⟨t,rt,pt,eb.ret br,si,fun h => absurd h (by decide),wr,read⟩

private theorem loadField {p base off len d} (r : Tail lsr s z) (pc : s.pc = p)
    (l : Level s.x i 1) (f : fixed p = some (.movRaxMem base off,len))
    (g : fixed (p+len) = some (.call d,5)) (dest : jump (p+len+5) d = 0x101010) :
    ∃ t, Tail lsr t z ∧ t.pc = p+len+5 ∧ Eff i s.x t.x ∧ t.x.r 6 = s.x.r 6 ∧
      writes t.log = writes s.log ++ Receipt.field (asWord (s.x.m.mem (s.x.r base + off))).toNat ∧
      (Paced lsr s → Paced lsr t) := by
  let a := BootSerialReturn.exec lsr (.movRaxMem base off) len s
  have ea : Eff i s.x a.x := eff_set _ _ (by decide) (by decide)
  obtain ⟨t,rt,pt,et,si,_,wr⟩ := invoke (r.next pc f) (congrArg (· + len) pc) g
    (ea.level l) (by decide) fieldOutput dest
  exact ⟨t,rt,pt,ea.trans et,si,wr⟩

private theorem finish (r : Tail lsr s z) (pc : s.pc = outer.ra) : z = s := by
  obtain ⟨_,run,_⟩ := r
  cases run with
  | refl => rfl
  | step f _ => rw [pc,show fixed outer.ra = none by decide] at f; contradiction

private theorem newline (r : Tail lsr s z) (pc : s.pc = 0x1003e6) (l : Level s.x i 1)
    (ret : s.x.m.mem (s.x.r RSP) = outer.ra) :
    writes z.log = writes s.log ++ [10] ∧ (Paced lsr s → Paced lsr z) := by
  let a := BootSerialReturn.exec lsr (.movAl 10) 2 s
  have ea : Eff i s.x a.x := eff_set _ _ (by decide) (by decide)
  have ra := r.next pc (show fixed 0x1003e6 = some (.movAl 10,2) by decide)
  obtain ⟨t,rt,pt,et,_,_,wr,read⟩ := invoke ra (show a.pc = 0x1003e8 from congrArg (· + 2) pc)
    (show fixed 0x1003e8 = some (.call 0xc44,5) by decide) (ea.level l) (by decide) put (by decide)
  have e := ea.trans et
  have ret' : t.x.m.mem (t.x.r RSP) = outer.ra := by rw [e.sp,e.rest _ (.inr (Nat.le_refl _)),ret]
  have rz := rt.next pt (show fixed (0x1003e8+5) = some (.ret,1) by decide)
  rw [finish rz ret']
  refine ⟨?_,read⟩
  change writes t.log = writes s.log ++ [UInt8.ofNat (al (setAl s.x 10))] at wr
  rw [al_setAl] at wr; exact wr

private theorem row (r : Tail lsr s z) (pc : s.pc = 0x1003cc) (l : Level s.x i 1)
    (ret : s.x.m.mem (s.x.r RSP) = outer.ra) (lo : s.x.r 6 + 8 < word i 2) :
    writes z.log = writes s.log ++ Receipt.line (asWord (s.x.m.mem (s.x.r 3 + 32))).toNat
      (asWord (s.x.m.mem (s.x.r 6))).toNat (asWord (s.x.m.mem (s.x.r 6 + 8))).toNat ∧
      (Paced lsr s → Paced lsr z) := by
  obtain ⟨a,ra,pa,ea,sa,wa,ca⟩ := loadField r pc l
    (show fixed 0x1003cc = some (.movRaxMem 3 32,4) by decide)
    (show fixed (0x1003cc+4) = some (.call 0xc3b,5) by decide) (by decide)
  obtain ⟨b,rb,pb,eb,sb,wb,cb⟩ := loadField ra pa (ea.level l)
    (show fixed 0x1003d5 = some (.movRaxMem 6 0,3) by decide)
    (show fixed (0x1003d5+3) = some (.call 0xc33,5) by decide) (by decide)
  have e := ea.trans eb
  obtain ⟨c,rc,pc',ec,_,wc,cc⟩ := loadField rb pb (e.level l)
    (show fixed 0x1003dd = some (.movRaxMem 6 8,4) by decide)
    (show fixed (0x1003dd+4) = some (.call 0xc2a,5) by decide) (by decide)
  have e' := e.trans ec
  have ret' : c.x.m.mem (c.x.r RSP) = outer.ra := by rw [e'.sp,e'.rest _ (.inr (Nat.le_refl _)),ret]
  obtain ⟨wn,cn⟩ := newline rc pc' (e'.level l) ret'
  refine ⟨?_,cn ∘ cc ∘ cb ∘ ca⟩
  rw [wn,wc,wb,wa,sb,sa,Nat.add_zero,
    ea.rest _ (.inl (by omega)),e.rest _ (.inl lo)]
  simp only [Receipt.line,List.append_assoc,Nat.add_zero]

open BootTraceSample

/-- The actual THR bytes of any completed valid-row run, for any LSR oracle.
The pointer is loaded from the interrupted job, as in `ServiceRun.Lane`. -/
private theorem serial_paced {x : XSt} {b : ByteArray} (cert : Receipt.accept b) (h : Incoming x i)
    (md : Metadata x i b)
    (run : BootSerialReturn.Run lsr (code b) (start x (x.m.mem (token i + 24))) t n)
    (pc : t.pc = outer.ra) :
    let f := sample x outer.ra
    writes t.log = Receipt.line f.slot.toNat f.ok.toNat f.value.toNat ∧ Paced lsr t := by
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
  have w := row (s := a) (z := t) (lsr := lsr) ⟨n,run,pc⟩ rfl level l.readback lo
  have eq : y.m.mem (y.r 3 + 24) = ptr := by
    rw [layout'.job,layout'.below _ (by cases i <;> decide)]
  dsimp only
  rw [eq]; exact ⟨w.1,w.2 ⟨.empty,fun _ _ => rfl⟩⟩

theorem serial {x : XSt} {b : ByteArray} (cert : Receipt.accept b) (h : Incoming x i)
    (md : Metadata x i b)
    (run : BootSerialReturn.Run lsr (code b) (start x (x.m.mem (token i + 24))) t n)
    (pc : t.pc = outer.ra) :
    let f := sample x outer.ra
    writes t.log = Receipt.line f.slot.toNat f.ok.toNat f.value.toNat :=
  (serial_paced cert h md run pc).1

/-- Every byte in the completed row follows exactly its first-ready polling sequence. -/
theorem ordered {x : XSt} {b : ByteArray} (cert : Receipt.accept b) (h : Incoming x i)
    (md : Metadata x i b)
    (run : BootSerialReturn.Run lsr (code b) (start x (x.m.mem (token i + 24))) t n)
    (pc : t.pc = outer.ra) :
    Ordered lsr t.reads t.log :=
  (serial_paced cert h md run pc).2.1

#print axioms ordered

/-- The same decoded run supplies the output bytes and the number of LSR
reads. Each write follows its first ready sample, not an arbitrary delay. -/
theorem read_cursor {x : XSt} {b : ByteArray} (cert : Receipt.accept b) (h : Incoming x i)
    (md : Metadata x i b)
    (run : BootSerialReturn.Run lsr (code b) (start x (x.m.mem (token i + 24))) t n)
    (pc : t.pc = outer.ra) (poll : Nat → Option Nat)
    (follows : ∀ n j, First lsr n j → poll n = some j) :
    (writes t.log).foldlM (fun j _ => poll j) 0 = some t.reads :=
  (serial_paced cert h md run pc).2.2 poll follows

open ServiceCertificate ServiceHandoff ServiceRetirement ServiceExitGate Guest
variable {b : Image} {uart : Receipt.Bytes} {B : Nat}

/-- The service row comes from the actual guest exit, not just a compatible
pair of output bytes. -/
theorem lane (ok : ServiceCapstone.check b = some uart) (exit : Exit.check b)
    (l : ServiceRun.Lane b i B lsr) :
    writes l.t.log = BootFaultPolicy.row (BootReportHistory.address i,answer b (jobId i)) := by
  have cert := (gate (ServicePolicy.admission_iff.mp (ServiceCapstone.accepted ok).1).1).2
  have w := serial cert l.incoming l.metadata l.serial l.pc
  rw [(l.guest.effect ok exit).2 outer.ra] at w
  dsimp only at w
  rw [w]
  cases answer b (jobId i) with
  | none => rfl
  | some v =>
    have lt : v.toNat < 2^64 := Nat.lt_trans v.toNat_lt (by decide)
    simp [Receipt.exitFrame,BootFaultPolicy.row,Nat.mod_eq_of_lt lt]

/-- Both port logs supply the complete row prefix of the admitted transcript.
The DONE banner is a separate suffix, not an event in either serial return. -/
theorem paired (ok : ServiceCapstone.check b = some uart) (exit : Exit.check b)
    (p : ServiceRun.Pair b B lsr) :
    writes p.a.t.log ++ writes p.d.t.log ++ Receipt.banner true = uart := by
  rw [lane ok exit,lane ok exit,(ServicePolicy.admission_iff.mp (ServiceCapstone.accepted ok).1).2.2,
    BootFaultPolicy.transcript_eq]
  simp only [BootFaultPolicy.render,BootFaultPolicy.ordered,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,List.append_assoc]
  <;> rfl

end FormLang.Architecture.ServicePortLog
