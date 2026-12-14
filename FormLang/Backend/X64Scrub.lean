import FormLang.Sys.KScrub
import FormLang.Backend.X64Sys
import FormLang.Backend.X64Abi

/-! Execution of the generated reset, in the sequential direct-map backend.
Word indices are relative to GP. Counts stop immediately before RET. -/
namespace FormLang.Backend.X64.Scrub
open Isa Sys KScrub

abbrev code := compile (gen scrub)

def body : List XInstr := [
  .movI 0 1, .movI 10 0, .lea 11 6 10, .lea 3 7 10,
  .test 11, .jz 10, .leaS 14 15 3, .st 14 10, .lea 3 3 0,
  .movR 14 11, .zero 13, .subR 14 0, .cmovb 14 13, .movR 11 14, .jmp (-10)]

abbrev image := body ++ [.ret]
abbrev reset := pro 0 ++ body ++ epi ++ [.ret]

theorem lowers : lowerA code = .ok image := rfl
theorem native_lowers : fnCode code 0 = .ok reset := rfl

structure Arena (E : Env) (p n : Nat) : Prop where
  bound : p + n < W
  win : ∀ i, i < n → Win E (p+i)

private theorem loop {E : Env} (n : Nat) (s : MSt) (one : s.regs 16 = 1)
    (left : s.regs 18 = n) (a : Arena E (s.regs 19) n) :
    ∃ u c, SRun code E 4 s 9 u c (11*n+2) := by
  induction n generalizing s with
  | zero =>
    have h := SRun.one (E := E) (s := s) (show fetch code 4 = some (.bz 18 5) from rfl) trivial
    simp only [stepI, left, ite_true] at h
    exact ⟨_, _, h⟩
  | succ n ih =>
    have h := SRun.one (E := E) (s := s) (show fetch code 4 = some (.bz 18 5) from rfl) trivial
    simp only [stepI, left, Nat.succ_ne_zero, ite_false] at h
    have st := SRun.one (E := E) (s := s) (show fetch code 5 = some (.basic (.st 19 17)) from rfl)
      (a.win 0 (by omega))
    let t := execB (.st 19 17) s
    have inc := SRun.one (E := E) (s := t) (show fetch code 6 = some (.basic (.add 19 19 16)) from rfl)
      (by change s.regs 19 + s.regs 16 < W; have := a.bound; omega)
    let v := execB (.add 19 19 16) t
    have dec := SRun.one (E := E) (s := v) (show fetch code 7 = some (.basic (.sub 18 18 16)) from rfl) trivial
    let w := execB (.sub 18 18 16) v
    have j := SRun.one (E := E) (s := w) (show fetch code 8 = some (.jmp (-4)) from rfl) trivial
    have ptr : w.regs 19 = s.regs 19 + 1 := by simp [w,v,t,execB,upd,one]
    have rest : Arena E (w.regs 19) n := by
      rw [ptr]
      constructor
      · have := a.bound; omega
      · intro i hi
        rw [Nat.add_assoc]; exact a.win _ (by omega)
    obtain ⟨u,c,r⟩ := ih w one (by simp [w,v,t,execB,upd,left,one]) rest
    refine ⟨u,_, (((((h.trans st).trans inc).trans dec).trans j).trans r).ncast ?_⟩
    change 11 + (11*n+2) = _
    omega

/-- Lift to the backend's guarded execution without assuming a safe trace.
ISA determinism transfers the existing source postcondition and cost. -/
theorem safe_run {E : Env} (s : MSt) (a : Arena E (s.regs 0) (s.regs 1)) :
    ∃ u, SRun code E 0 s code.length u (scrubCost (s.regs 1)) (11*s.regs 1+6) ∧
      Cleared s u (s.regs 1) ∧ Preserved s u := by
  have h := SRun.one (E := E) (s := s) (show fetch code 0 = some (.basic (.li 16 1)) from rfl) trivial
  let t := execB (.li 16 1) s
  have z := SRun.one (E := E) (s := t) (show fetch code 1 = some (.basic (.li 17 0)) from rfl) trivial
  let v := execB (.li 17 0) t
  have b := a.bound
  have l := SRun.one (E := E) (s := v) (show fetch code 2 = some (.basic (.add 18 1 17)) from rfl)
    (by change s.regs 1 + 0 < W; omega)
  let w := execB (.add 18 1 17) v
  have p := SRun.one (E := E) (s := w) (show fetch code 3 = some (.basic (.add 19 0 17)) from rfl)
    (by change s.regs 0 + 0 < W; omega)
  obtain ⟨u,c,r⟩ := loop (s.regs 1) (execB (.add 19 0 17) w) rfl rfl a
  have run := (((h.trans z).trans l).trans p).trans r
  obtain ⟨y,e,m,f⟩ := scrub_isa s
  obtain ⟨rfl,eq⟩ := Steps.det (show fetch code 9 = none from rfl) run.toSteps e
  exact ⟨u, (run.cast rfl rfl eq).ncast (by change 4 + (11*s.regs 1+2) = _; omega), m, f⟩

private theorem take_run {E : Env} {pc s d u c endPc v cost n}
    (path : Steps code pc s d u c) (stop : fetch code endPc = none)
    (full : SRun code E pc s endPc v cost n) :
    ∃ r, r ≤ n ∧ SRun code E pc s d u c r := by
  induction path generalizing cost n with
  | refl => exact ⟨0,Nat.zero_le _,.refl⟩
  | step f h _ ih =>
    cases full with
    | refl => rw [stop] at f; contradiction
    | step g e safe rest =>
      rw [f] at g; cases g
      rw [h] at e; cases e
      obtain ⟨r,b,run⟩ := ih rest
      exact ⟨_,Nat.add_le_add_left b _,.step f h safe run⟩

/-- Any ISA prefix admits backend simulation, with no safety premise on path. -/
theorem simulate_prefix {E s t pc u c} (h : Rel E s t) (a : Arena E (s.regs 0) (s.regs 1))
    (path : Steps code 0 s pc u c) :
    ∃ r v, r ≤ 11*s.regs 1+6 ∧ SRun code E 0 s pc u c r ∧
      XSteps image 0 t (start code pc.toNat) v r ∧ Rel E u v := by
  obtain ⟨_,run,_⟩ := safe_run s a
  obtain ⟨r,b,part⟩ := take_run path rfl run
  obtain ⟨v,x,y,_⟩ := sim lowers part t (by decide) (by decide) h
  exact ⟨r,v,b,part,x,y⟩

/-- Core execution and representation of the exact erased interval. -/
theorem execute {E s t} (h : Rel E s t) (a : Arena E (s.regs 0) (s.regs 1)) :
    ∃ u v, XSteps image 0 t 15 v (11*s.regs 1+6) ∧ Rel E u v ∧
      Cleared s u (s.regs 1) ∧ Preserved s u ∧ fetchX image 15 = some .ret := by
  obtain ⟨u,r,m,f⟩ := safe_run s a
  obtain ⟨_,v,x,y,z⟩ := compile_correct lowers r h
  exact ⟨u,v,x,y,m,f,z⟩

/-- Physical word-start addresses. Even memory outside the represented window
is unchanged by a core prefix unless it is one of the first k stores. -/
def addr (gp p i : Nat) := gp + 8*(p+i) - X86.KBASE

def Erased (gp p k : Nat) (t v : XSt) : Prop :=
  (∀ i, i < k → v.m.mem (addr gp p i) = 0) ∧
  ∀ q, (∀ i, i < k → q ≠ addr gp p i) → v.m.mem q = t.m.mem q

/-- k counts retired stores, including the one preceding the pointer increment.
At PCs 12 and 13 the decremented counter is still in the temporary. The machine stays
in supervisor mode (`cpl ≠ 3`), as the arena is in the supervisor-only direct map. -/
def Prefix (gp p n k : Nat) (pc : Int) (v : XSt) : Prop :=
  v.m.cpl ≠ 3 ∧ k ≤ n ∧ v.r 15 = gp ∧ v.r 7 = p ∧ v.r 6 = n ∧
  (pc < 4 → k = 0) ∧ (pc ≥ 1 → v.r 0 = 1) ∧ (pc ≥ 2 → v.r 10 = 0) ∧
  (pc ≥ 3 → v.r 11 + k = n + (if 8 ≤ pc ∧ pc ≤ 13 then 1 else 0)) ∧
  (pc ≥ 4 → v.r 3 + (if pc = 8 then 1 else 0) = p+k) ∧
  (pc = 5 → (v.zf = true ↔ v.r 11 = 0)) ∧
  (6 ≤ pc ∧ pc ≤ 11 → v.r 11 ≠ 0) ∧
  (pc = 7 → v.r 14 = gp + 8*(p+k)) ∧
  (pc = 10 ∨ pc = 11 → v.r 14 = v.r 11) ∧
  (pc = 12 ∨ pc = 13 → v.r 14 + k = n ∧ v.cf = false) ∧
  (pc = 15 → k = n)

private def Checks (P : Int → XInstr → Prop) (k : Nat) : List XInstr → Prop
  | [] => True
  | i :: is => P k i ∧ Checks P (k+1) is

private theorem checked {P C} (h : Checks P 0 C) {pc i} (hf : fetchX C pc = some i) :
    P pc i := by
  unfold fetchX at hf
  split at hf <;> rename_i hn
  · suffices ∀ k j : Nat, Checks P k C → C[j]? = some i → P (↑(k+j)) i by
      simpa [Int.toNat_of_nonneg hn] using this 0 pc.toNat h hf
    clear h hf
    induction C with
    | nil => simp
    | cons a l ih =>
      intro k j hc hj
      cases j with
      | zero => simp at hj; subst i; exact hc.1
      | succ j =>
        rw [show k + j.succ = k+1+j by omega]
        exact ih _ _ hc.2 hj
  · contradiction

private def Check (gp p n : Nat) (pc : Int) (i : XInstr) : Prop :=
  ∀ k v, Prefix gp p n k pc v → ∀ d, next i pc v = some d →
    Prefix gp p n (if pc = 7 then k+1 else k) d (exec1 i v)

set_option maxHeartbeats 3000000 in
private theorem check {E p n} (a : Arena E p n) : Checks (Check E.gp p n) 0 image := by
  have bound := a.bound
  repeat' first | exact True.intro | apply And.intro
  all_goals
    intro k v h d hd
    simp [next] at hd
  all_goals
    try subst d
    simp [Prefix] at h
    simp [Prefix, exec1, x86_mov, x86_add]
    try omega
  · simp [XSt.r] at *; omega
  · cases hz : v.zf <;> simp [hz] at h ⊢ <;> omega
  · have lo := (a.win k (by omega)).1
    rw [x86_st (by omega) h.1]
    simp only [setM_r, setM_cpl]; simp only [h.1, not_false_eq_true, true_and]; omega
  · simp [XSt.r, XSt.set, X86.upd] at *; omega
  · simp [XSt.r, XSt.set, X86.upd, wr] at *; omega
  · have hc : v.cf = false := by simp_all
    simp [hc]; omega

/-- Number of retired instructions at a prefix, correcting for the store
already counted at PCs 8..14 and for the taken exit branch at PC 15. -/
def ticks (k : Nat) (pc : Int) : Int :=
  11 * (k : Int) + pc - (if pc = 15 then 9 else if 8 ≤ pc then 11 else 0)

private theorem clock : Checks (fun pc i => ∀ k v d, next i pc v = some d →
    ticks (if pc = 7 then k+1 else k) d = ticks k pc + 1) 0 image := by
  repeat' first | exact True.intro | apply And.intro
  all_goals intro k v d hd; simp [next] at hd
  all_goals subst d; simp [ticks] <;> repeat' split
  all_goals omega

/-- The only memory instruction before RET is the full-word store at PC 7. -/
private theorem effects : Checks (fun pc i => if pc = 7 then i = .st 14 10 else
    (match i with
     | .ld .. | .ldz .. | .st .. | .stn .. | .push .. | .pop .. => False
     | _ => True) ∧ ∀ v, (exec1 i v).m.mem = v.m.mem) 0 image := by
  simp [image, body, Checks, exec1, x86_mov, x86_add]
  intro v; split <;> rfl

private theorem advance {E p n k pc i v t} (a : Arena E p n)
    (h : Prefix E.gp p n k pc v) (m : Erased E.gp p k t v) (f : fetchX image pc = some i) :
    Erased E.gp p (if pc = 7 then k+1 else k) t (exec1 i v) := by
  have g := checked effects f
  split at g <;> rename_i hp
  · subst pc i
    simp [Prefix] at h
    have lo := (a.win k (by omega)).1
    have ra : v.r 14 = E.gp + 8*(p+k) := by omega
    have z : v.r 10 = 0 := by omega
    simp only [ite_true,exec1,x86_st (show X86.KBASE ≤ v.r 14 by omega) h.1]
    unfold Erased
    simp only [setM_mem,ra,z,X86.upd]
    constructor
    · intro j hj
      split
      · rfl
      · rename_i neq
        have ne : j ≠ k := fun e => neq (by rw [e]; rfl)
        exact m.1 j (by omega)
    · intro q hq
      unfold addr at hq
      rw [ite_eq_right (hq k (by omega))]
      exact m.2 q fun j hj => hq j (by omega)
  · unfold Erased
    rw [ite_eq_right hp,g.2]; exact m

/-- All x86 prefixes, including stops inside a lowered ISA instruction. -/
theorem x86_prefix {E p n} {t v : XSt} {pc r} (a : Arena E p n) (gp : t.r 15 = E.gp)
    (base : t.r 7 = p) (len : t.r 6 = n) (sup : t.m.cpl ≠ 3) (run : XSteps image 0 t pc v r) :
    ∃ k, Prefix E.gp p n k pc v ∧ Erased E.gp p k t v ∧ ticks k pc = r := by
  suffices ∀ {j w d u l}, XSteps image j w d u l → ∀ k, Prefix E.gp p n k j w →
      Erased E.gp p k t w → ∃ b, Prefix E.gp p n b d u ∧ Erased E.gp p b t u ∧
        ticks b d = ticks k j + l by
    simpa [ticks] using this run 0 (by simp [Prefix,gp,base,len,sup]) (by simp [Erased])
  intro j w d u l path
  induction path with
  | refl => exact fun k h m => ⟨k,h,m,by simp⟩
  | step f nx _ ih =>
    intro k h m
    obtain ⟨b,inv,mem,eq⟩ := ih _ (checked (check a) f k _ h _ nx) (advance a h m f)
    rw [checked clock f k _ _ nx] at eq
    exact ⟨b,inv,mem,by omega⟩

/-- A fetched data access can only write zero to the next in-window word.
RET is the terminal instruction, not a step of the core. -/
theorem access {E p n} {t v : XSt} {pc r i} (a : Arena E p n) (gp : t.r 15 = E.gp)
    (base : t.r 7 = p) (len : t.r 6 = n) (sup : t.m.cpl ≠ 3) (run : XSteps image 0 t pc v r)
    (f : fetchX image pc = some i) :
    match i with
    | .st ra rs => ∃ k, k < n ∧ r = 11*k+7 ∧ Erased E.gp p k t v ∧
        v.r ra = E.gp + 8*(p+k) ∧ Win E (p+k) ∧ v.r rs = 0
    | .ld .. | .ldz .. | .stn .. | .push .. | .pop .. => False
    | _ => True := by
  obtain ⟨k,h,m,c⟩ := x86_prefix a gp base len sup run
  have g := checked effects f
  split at g <;> rename_i hp
  · subst pc i
    simp [Prefix] at h
    simp [ticks] at c
    exact ⟨k,by omega,by omega,m,by omega,a.win k (by omega),by omega⟩
  · cases i <;> first | trivial | exact False.elim g.1

theorem at_ret {E p n} {t v : XSt} {r} (a : Arena E p n) (gp : t.r 15 = E.gp)
    (base : t.r 7 = p) (len : t.r 6 = n) (sup : t.m.cpl ≠ 3) (run : XSteps image 0 t 15 v r) :
    r = 11*n+6 ∧ Erased E.gp p n t v := by
  obtain ⟨k,h,m,c⟩ := x86_prefix a gp base len sup run
  simp [Prefix] at h
  simp [ticks] at c
  exact ⟨by omega, (show k = n by omega) ▸ m⟩

/-- Entry assumptions for the GP=0 function emitted as form_reset. The model
uses the high direct map for both the arena and the wrapper stack. -/
structure Entry (t : XSt) (p n : Nat) : Prop where
  stack : X86.KBASE + 48 ≤ t.r RSP
  base : t.r 7 = p
  len : t.r 6 = n
  words : ∀ r q, homeO r = some q → t.r q < W
  memory : ∀ j, Win (wEnv 0 t) j → t.m.mem (8*j - X86.KBASE) < W
  arena : Arena (wEnv 0 t) p n
  /-- Supervisor mode: the arena and stack are in the supervisor-only direct map. -/
  supervisor : t.m.cpl ≠ 3

/-- Full SysV wrapper up to RET. The frame contains six save slots and the
return address, so the data-memory equation here is for Win, not all RAM. -/
def Returned (p n : Nat) (t v : XSt) : Prop :=
  (∀ q ∈ saved, v.r q = t.r q) ∧ v.r RSP = t.r RSP ∧
  v.m.mem (t.r RSP - X86.KBASE) = t.m.mem (t.r RSP - X86.KBASE) ∧ v.df = t.df ∧
  ∀ j, Win (wEnv 0 t) j → v.m.mem (8*j - X86.KBASE) =
    if p ≤ j ∧ j < p+n then 0 else t.m.mem (8*j - X86.KBASE)

theorem wrapped {t p n} (e : Entry t p n) :
    ∃ v, XSteps reset 0 t 28 v (11*n+19) ∧ fetchX reset 28 = some .ret ∧ Returned p n t v := by
  let s : MSt := ⟨fun r => t.r ((homeO r).getD 0), fun j => t.m.mem (8*j - X86.KBASE)⟩
  have b : s.regs 0 = p := e.base
  have l : s.regs 1 = n := e.len
  have reg : ∀ r q, homeO r = some q → t.r q = s.regs r := by
    intro r q h; simp [s,h]
  obtain ⟨u,r,m,_⟩ := safe_run (E := wEnv 0 t) s (by rw [b,l]; exact e.arena)
  obtain ⟨_,v,x,f,sv,sp,ra,df,mem⟩ := wrapper_correct native_lowers e.stack e.supervisor r reg
    (fun i q h => by rw [← reg i q h]; exact e.words i q h)
    (fun j _ => by simp [s]) e.memory
  rw [l, show 7 + (11*n+6) + 6 = 11*n+19 by omega] at x
  refine ⟨v,x,f,sv,sp,ra,df,?_⟩
  intro j hj
  have eq := mem j hj
  rw [Nat.zero_add,m j,b,l] at eq
  exact eq

/-- Two contiguous private pages, as in end_service (8192 bytes). -/
theorem native_1024 {t p} (e : Entry t p 1024) :
    ∃ v, XSteps reset 0 t 28 v 11283 ∧ fetchX reset 28 = some .ret ∧
      Returned p 1024 t v ∧ ∀ i, i < 1024 → v.m.mem (8*(p+i) - X86.KBASE) = 0 := by
  obtain ⟨v,x,f,h⟩ := wrapped e
  refine ⟨v,x,f,h,?_⟩
  intro i hi
  rw [h.2.2.2.2 _ (e.arena.win i hi),ite_eq_left (by omega)]

end FormLang.Backend.X64.Scrub
