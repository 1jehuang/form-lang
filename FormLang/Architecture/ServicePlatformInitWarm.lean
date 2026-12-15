import FormLang.Architecture.ServicePlatformCall
import FormLang.Backend.X64QuotaLow

namespace FormLang.Architecture.ServicePlatformInitWarm
open Backend.X64 Backend.X64ShippedAccept BootByteWalk ServicePlatformCall X86

private def fill (t : BootImageEntry.Cache) (a : Nat) := fun q v =>
  if q = 0 ∧ v = vpn a then some (2^63 + a / 4096 * 4096 + 66) else t q v

private theorem request (s : X86.MSt) (a : Nat) (ha : a = 0x600200 ∨ a = 0x4001e0)
    (pc : pcid s = 0) (mode : s.cpl = 0) (miss : look s.tlb 0 (vpn a) = none)
    (st : start s a = (1,0x105000,true,true,false))
    (e : s.mem (0x105000 + idx a 1) = 2^63 + a / 2^21 * 2^21 + 131) :
    BootCacheLive.translated s a true = {s with
      tlb := fill s.tlb a
      mem := upd (upd s.mem (0x105000 + idx a 1) (setA (s.mem (0x105000 + idx a 1))))
        (0x105000 + idx a 1) (2^63 + a / 2^21 * 2^21 + 227)} := by
  have lo : ¬ KBASE ≤ a := by unfold KBASE; omega
  have perm : allowed s true true false 0 = true := by simp [allowed, mode]
  have walk : walkFrom s a = (some ⟨a / 4096 * 4096,true,false,false,
      0x105000 + idx a 1,true,0⟩,1,
      upd s.mem (0x105000 + idx a 1) (setA (s.mem (0x105000 + idx a 1)))) := by
    simp only [walkFrom,st,walkL,e]
    rcases ha with rfl|rfl <;> rfl
  simp only [BootCacheLive.translated,xlate,ite_eq_right lo,hitOk,pc,miss,
    Bool.false_eq_true,ite_false,xmiss,walk,perm,ite_true,Bool.true_or,e]
  simp only [upd,ite_true]
  rcases ha with rfl|rfl <;> rfl

private theorem call_psc (x : XSt) (hit : Dispatch.Low.Hit x.m (x.r RSP - 8) true) :
    (BootCallSite.call x 0x10011b).m.psc = fillPsc x.m (x.r RSP - 8) := by
  let t := (x.set 0 0x10011b).set RSP (x.r RSP - 8)
  have tr := Dispatch.Low.translate (m := t.m) (a := t.m.reg RSP) (w := true) hit
  change (X86.step (.st RSP 0) t.m).1.psc = _
  simp only [X86.step,tr]
  rfl

private theorem cached (s : X86.MSt) (cr : s.cr3 = 0x103000)
    (cold : ∀ q k j, s.psc q k j = none)
    (r : s.mem 0x103000 = 0x104007) (p : s.mem 0x104000 = 0x105007) :
    (∀ j, j ≠ 0 → fillPsc s 0x10cf48 0 0 j = none) ∧
    fillPsc s 0x10cf48 0 1 0 = some (0x105000,true,true,false) := by
  have pc : pcid s = 0 := by rw [pcid,cr]
  have rt : X86.root s = 0x103000 := by rw [X86.root,cr]
  constructor
  · intro j ne
    simp only [fillPsc,show ¬ KBASE ≤ 0x10cf48 by decide,ite_false,
      show pkey 0x10cf48 0 = 0 by decide,ne,and_false,cold]
  · simp only [fillPsc,show ¬ KBASE ≤ 0x10cf48 by decide,ite_false,pc,rt,
      show pkey 0x10cf48 1 = 0 by decide]
    simp only [pre,show idx 0x10cf48 3 = 0 by decide,show idx 0x10cf48 2 = 0 by decide,
      Nat.add_zero,r,show nextBase 0x104007 = 0x104000 by decide,p]
    rfl

private def walks (s : X86.MSt) :=
  BootCacheLive.translated (BootCacheLive.translated s 0x600200 true) 0x4001e0 true

private theorem both (s : X86.MSt) (pc : pcid s = 0) (mode : s.cpl = 0)
    (cur : look s.tlb 0 0x400 = none) (acct : look s.tlb 0 0x600 = none)
    (st : ∀ a, a = 0x600200 ∨ a = 0x4001e0 → start s a = (1,0x105000,true,true,false))
    (e2 : s.mem 0x105002 = 2^63 + 0x400083) (e3 : s.mem 0x105003 = 2^63 + 0x600083) :
    (walks s).tlb = fill (fill s.tlb 0x600200) 0x4001e0 ∧
    ∀ a, ((a < 0x103000 ∨ 0x106000 ≤ a) ∨ a % 4096 = 0) → (walks s).mem a = s.mem a := by
  have first := request s 0x600200 (.inl rfl) pc mode acct (st _ (.inl rfl)) e3
  let t := BootCacheLive.translated s 0x600200 true
  have miss : look t.tlb 0 0x400 = none := by unfold t; rw [first]; exact cur
  have ent : t.mem 0x105002 = 2^63 + 0x400083 := by unfold t; rw [first]; exact e2
  have second := request t 0x4001e0 (.inr rfl) pc mode miss (st _ (.inr rfl)) ent
  unfold walks
  rw [second]
  unfold t
  rw [first]
  refine ⟨rfl,?_⟩
  intro a ha
  simp only [upd,show idx 0x4001e0 1 = 2 by decide,show idx 0x600200 1 = 3 by decide,
    ite_eq_right (show a ≠ 0x105000 + 2 by omega),ite_eq_right (show a ≠ 0x105000 + 3 by omega)]

private theorem hits (s : X86.MSt) (t : BootImageEntry.Cache) (pc : pcid s = 0)
    (mode : s.cpl = 0) (tlb : s.tlb = fill (fill t 0x600200) 0x4001e0)
    (a : Nat) (ha : a = 0x600200 ∨ a = 0x4001e0) (w : Bool) : Dispatch.Low.Hit s a w := by
  have perm : allowed s w true false 0 = true := by simp [allowed, mode]
  refine ⟨by unfold KBASE; omega,2^63 + a / 4096 * 4096 + 66,?_,?_,?_,?_⟩
  · rw [pc,tlb]; rcases ha with rfl|rfl <;> rfl
  · rcases ha with rfl|rfl <;> cases w <;> rfl
  · rcases ha with rfl|rfl <;> exact perm
  · rcases ha with rfl|rfl <;> rfl

/-- X86.walkL uses table *indices*, whereas the CALL memory uses byte offsets.
Interpret only the supervisor table cells, preserving the CALL data projection. -/
private def cells (s : X86.MSt) :=
  {s with mem := fun a =>
      if 0x103000 ≤ a ∧ a < 0x106000 ∧ a % 4096 < 512 then
        BootCacheWalk.tableWordView s.mem a else s.mem a}

def warm (x : XSt) : XSt := {x with m := walks (cells x.m)}

structure Ready (x y : XSt) : Prop where
  hot : Quota.Low.Hot y
  stack : ∀ a, 0x10c000 ≤ a → a < 0x10d000 → ∀ w, Dispatch.Low.Hit y.m a w
  frame : ∀ a, (a < 0x103000 ∨ 0x106000 ≤ a) → y.m.mem a = x.m.mem a
  sp : y.r RSP = 0x10cf48
  words : ∀ r q, homeO r = some q → y.r q < W

private theorem result (x : XSt) (pc : pcid x.m = 0) (mode : x.m.cpl = 0)
    (tlb : (warm x).m.tlb = fill (fill x.m.tlb 0x600200) 0x4001e0)
    (stk : ∀ w, Dispatch.Low.Hit x.m 0x10cf48 w) :
    Quota.Low.Hot (warm x) ∧ ∀ a, 0x10c000 ≤ a → a < 0x10d000 → ∀ w,
      Dispatch.Low.Hit (warm x).m a w := by
  constructor
  · intro a ha w
    have hit := hits (warm x).m _ pc mode tlb
    rcases ha with rfl|h
    · exact hit _ (.inr rfl) w
    · apply BootInterrupt.same_page (hit _ (.inl rfl) w) <;> simp only [KBASE,vpn] <;> omega
  · intro a lo hi w
    apply BootInterrupt.same_page (a := 0x10cf48) _ (by unfold KBASE; omega) (by unfold vpn; omega)
    obtain ⟨l,f,k,d,p,b⟩ := stk w
    refine ⟨l,f,?_,d,p,b⟩
    rw [tlb,show pcid (warm x).m = 0 from pc]
    rw [pc] at k
    exact k

private theorem prefixReady (x : XSt) (hit : Dispatch.Low.Hit x.m 0x10cf48 true)
    (sp : x.r RSP - 8 = 0x10cf48)
    (cr : x.m.cr3 = 0x103000) (cold : ∀ q k j, x.m.psc q k j = none)
    (pc : pcid (BootCallSite.call x 0x10011b).m = 0)
    (r : x.m.mem 0x103000 = 0x104007) (u : x.m.mem 0x104000 = 0x105007) :
    ∀ a, a = 0x600200 ∨ a = 0x4001e0 →
      start (BootCallSite.call x 0x10011b).m a = (1,0x105000,true,true,false) := by
  have c := cached x.m cr cold r u
  have p := call_psc x (by rw [sp]; exact hit)
  rw [sp] at p
  intro a ha
  have j : pkey a 0 ≠ 0 := by rcases ha with rfl|rfl <;> decide
  have k : pkey a 1 = 0 := by rcases ha with rfl|rfl <;> decide
  simp only [X86.start,p,pc,c.1 _ j,k,c.2]

private theorem cell_eq (s : X86.MSt) : (cells s).mem 0x105002 = s.mem 0x105010 ∧
    (cells s).mem 0x105003 = s.mem 0x105018 := ⟨rfl,rfl⟩

private theorem entries {initial ram : Bytes} (h : ServicePlatform.Handoff initial ram) :
    (cells (after ram).m).mem 0x105002 = 2^63 + 0x400083 ∧
    (cells (after ram).m).mem 0x105003 = 2^63 + 0x600083 := by
  have page (i : Nat) (hi : i < 512) := (ServicePlatform.tables h .a 2 (by decide) i hi).trans
    (Sys.KBootPages.checked (Bool.and_eq_true_iff.mp staged_pages).1 .a 2 (by decide) i hi)
  rw [(cell_eq _).1,(cell_eq _).2,(issued h).mem]
  simp only [upd,ite_eq_right (show 0x105010 ≠ BootWrapped.stack false by decide),
    ite_eq_right (show 0x105018 ≠ BootWrapped.stack false by decide)]
  exact ⟨page 2 (by decide),page 3 (by decide)⟩

private def Prepared (x : XSt) : Prop :=
  Ready x (warm x) ∧ ∀ a, a % 4096 = 0 → (warm x).m.mem a = x.m.mem a

private theorem pageBase (s : X86.MSt) (a : Nat) (ha : a % 4096 = 0) :
    (cells s).mem a = s.mem a := by
  simp only [cells,BootCacheWalk.tableWordView,show a / 4096 * 4096 + 8 * (a % 4096) = a by omega,
    ite_self]

private theorem warmed (y : XSt) (pc : pcid y.m = 0) (cpl : y.m.cpl = 0)
    (hit : ∀ w, Dispatch.Low.Hit y.m 0x10cf48 w)
    (rsp : y.r RSP = 0x10cf48) (zero : ∀ q, q ≠ RSP → y.r q = 0)
    (cur : look y.m.tlb 0 0x400 = none) (acct : look y.m.tlb 0 0x600 = none)
    (pre : ∀ a, a = 0x600200 ∨ a = 0x4001e0 → start (cells y.m) a = (1,0x105000,true,true,false))
    (ent : (cells y.m).mem 0x105002 = 2^63 + 0x400083 ∧
      (cells y.m).mem 0x105003 = 2^63 + 0x600083) : Prepared y := by
  obtain ⟨fillEq,frame⟩ := both (cells y.m) pc cpl cur acct pre ent.1 ent.2
  obtain ⟨hot,stk⟩ := result y pc cpl fillEq hit
  refine ⟨⟨hot,stk,?_,rsp,?_⟩,?_⟩
  · intro a ha
    exact (frame a (.inl ha)).trans (ite_eq_right (by omega))
  · intro _ q _
    change y.r q < W
    by_cases eq : q = RSP
    · rw [eq,rsp]; decide
    · rw [zero q eq]; decide
  · exact fun a ha => (frame a (.inr ha)).trans (pageBase y.m a ha)

private theorem prepareReady (x : XSt) (sp : x.r RSP - 8 = 0x10cf48)
    (hit : ∀ w, Dispatch.Low.Hit x.m 0x10cf48 w)
    (cr : x.m.cr3 = 0x103000) (cold : ∀ q k j, x.m.psc q k j = none)
    (cur : look x.m.tlb 0 0x400 = none) (acct : look x.m.tlb 0 0x600 = none)
    (mode : x.m.cpl = 0) (zero : ∀ q, q ≠ RSP → x.r q = 0)
    (r : x.m.mem 0x103000 = 0x104007) (u : x.m.mem 0x104000 = 0x105007)
    (ent : (cells (BootCallSite.call x 0x10011b).m).mem 0x105002 = 2^63 + 0x400083 ∧
      (cells (BootCallSite.call x 0x10011b).m).mem 0x105003 = 2^63 + 0x600083) :
    Prepared (BootCallSite.call x 0x10011b) := by
  let y := BootCallSite.call x 0x10011b
  have step := BootCallSite.call_step x 0x10011b (by rw [sp]; exact hit true)
  have stable : Dispatch.Low.Stable x y := step.2.2.2.2
  have pc : pcid y.m = 0 := by rw [pcid,stable.cr3,cr]
  have cpl := stable.cpl.trans mode
  rw [← stable.tlb] at cur acct
  have pre := prefixReady x (hit true) sp cr cold pc r u
  exact warmed y pc cpl (fun w => stable.hit (hit w)) (step.1.trans sp)
    (fun q eq => (step.2.1 q eq).trans (zero q eq)) cur acct pre ent

private theorem transfer (x y : XSt) (mem : Nat → Nat) (w : Bool)
    (hit : Dispatch.Low.Hit x.m (BootWrapped.stack false) w) :
    let z := ServiceExitGate.supervisor x y
    let t : XSt := {z with m := {z.m with mem}}
    Dispatch.Low.Hit (t.set RSP (BootInterrupt.frame false)).m 0x10cf48 w := hit

private theorem prepared {initial ram : Bytes} (h : ServicePlatform.Handoff initial ram) :
    Prepared (after ram) := by
  obtain ⟨m,t,eq,cur,acct⟩ := BootImageEntry.projected Backend.X64ShippedPaired.staged_paired
  have mem : (before ram).m.mem = word ram := congrArg word (ServicePlatform.reload h)
  refine prepareReady (before ram) rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (by rw [mem]; exact ServicePlatform.low_tables h .a 0 (by decide))
    (by rw [mem]; exact ServicePlatform.low_tables h .a 1 (by decide)) (entries h)
  · intro w
    exact transfer (BootImageEntry.prepare staged) (BootExitContext.user staged false)
      (word (ServiceLoader.load staged ram)) w
      ((BootImageEntry.admitted Backend.X64ShippedPaired.staged_paired).2.2 false w)
  all_goals simp only [before,ServiceLoader.state,ServiceStart.kernel,ServiceExitGate.supervisor,
    XSt.r,XSt.set,eq,BootImageEntry.projection]
  all_goals first | exact cur | exact acct | rfl | intro q k j; trivial | intro q hq; exact ite_eq_right hq

theorem ready {initial ram : Bytes} (h : ServicePlatform.Handoff initial ram) :
    Ready (after ram) (warm (after ram)) := (prepared h).1

/-- Index zero has the same address in the byte and table views. -/
theorem first {initial ram : Bytes} (h : ServicePlatform.Handoff initial ram)
    (a : Nat) (aligned : a % 4096 = 0) :
    (warm (after ram)).m.mem a = word ram a := by
  rw [(prepared h).2 a aligned, (issued h).mem]
  have stk : BootWrapped.stack false = 0x10cf48 := rfl
  exact ite_eq_right (by omega)

end FormLang.Architecture.ServicePlatformInitWarm
