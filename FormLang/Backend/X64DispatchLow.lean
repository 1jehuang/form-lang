import FormLang.Backend.X64Dispatch

/-!
Sequential execution of `Dispatch.body` only (no wrapper, RET or instruction fetch
translation). R15 is zero. RDI, RSI and RCX are word indices, RDX is the resume
token. The current and peer indices differ. The result may alias either.
All three scaled addresses are below KBASE and have permitted identity TLB hits
in the active context. Stores require cached D, avoiding page-table A/D writes.
No cache contents other than these translations are assumed. As in `exec1`,
data are naturals, with no token interpretation or truncation. The frame is on
physical memory, not on the data or paging-structure caches.
-/
namespace FormLang.Backend.X64.Dispatch.Low
open Isa Architecture.BootDispatch

def Hit (m : X86.MSt) (a : Nat) (write : Bool) : Prop :=
  a < X86.KBASE ∧ ∃ f, X86.look m.tlb (X86.pcid m) (X86.vpn a) = some f ∧
    (!write || X86.dBit f) = true ∧
    X86.allowed m write (X86.wBit f) (X86.uBit f) (X86.pkOf f) = true ∧
    X86.fr f + a % 4096 = a

theorem translate {m a w} (h : Hit m a w) :
    X86.xlate m a w = (some a, m.tlb, 0, m.mem) := by
  obtain ⟨lo, f, look, dirty, perm, addr⟩ := h
  simp only [X86.xlate, Nat.not_le.mpr lo, ite_false, X86.hitOk, look, dirty,
    ite_true, Option.getD_some, perm, addr]

structure Entry (t : XSt) : Prop where
  base : t.r 15 = 0
  sep : t.r 6 ≠ t.r 7
  current : Hit t.m (8 * t.r 7) true
  peer : Hit t.m (8 * t.r 6) false
  result : Hit t.m (8 * t.r 1) true

private def touch (t : XSt) (a : Nat) : XSt :=
  { t with m := { t.m with psc := X86.fillPsc t.m a, dc := X86.dcAcc t.m a a } }

private def put (t : XSt) (a v : Nat) : XSt :=
  { t with m := { t.m with mem := X86.upd t.m.mem a v } }

private theorem store (t : XSt) (r a : Nat) (h : Hit t.m a true) :
    exec1 (.st 14 r) (t.set 14 a) = put (touch (t.set 14 a) a) a ((t.set 14 a).r r) := by
  have tr := translate (m := (t.set 14 a).m) (a := a) (w := true) h
  have eq : (t.set 14 a).m.reg 14 = a := by change (t.set 14 a).r 14 = a; simp
  simp only [exec1, x86, X86.step, eq, tr]
  rfl

private theorem load (t : XSt) (a : Nat) (h : Hit t.m a false) :
    exec1 (.ld 0 14) (t.set 14 a) = (touch (t.set 14 a) a).set 0 (t.m.mem a) := by
  have tr := translate (m := (t.set 14 a).m) (a := a) (w := false) h
  have eq : (t.set 14 a).m.reg 14 = a := by change (t.set 14 a).r 14 = a; simp
  simp only [exec1, x86, X86.step, eq, tr]
  rfl

def view (t : XSt) : MSt :=
  ⟨fun r => t.r ((homeO r).getD 0), fun j => t.m.mem (8*j)⟩

def writes (t : XSt) := X86.upd (X86.upd t.m.mem (8*t.r 7) (t.r 2)) (8*t.r 1)
  (pick (t.r 2) (t.m.mem (8*t.r 6)))

/-- The body preserves the addressing base and all fields used by `Hit`.
Memory, data cache and paging-structure cache need not be unchanged. -/
structure Preserved (t v : XSt) : Prop where
  base : v.r 15 = t.r 15
  tlb : v.m.tlb = t.m.tlb
  cr3 : v.m.cr3 = t.m.cr3
  cpl : v.m.cpl = t.m.cpl
  smap : v.m.smap = t.m.smap
  ac : v.m.ac = t.m.ac
  pkru : v.m.pkru = t.m.pkru

theorem Preserved.hit {t v : XSt} (p : Preserved t v) {a w} (h : Hit t.m a w) :
    Hit v.m a w := by
  simpa only [Hit, X86.pcid, X86.allowed, p.tlb, p.cr3, p.cpl, p.smap, p.ac, p.pkru] using h

theorem run {t : XSt} (e : Entry t) :
    ∃ v, XSteps body 0 t 11 v (ticks (t.m.mem (8*t.r 6))) ∧
      v.m.mem = writes t ∧ Preserved t v := by
  let c := 8*t.r 7
  let p := 8*t.r 6
  let d := 8*t.r 1
  let u := put (touch (t.set 14 c) c) c (t.r 2)
  let l := (touch (u.set 14 p) p).set 0 (t.m.mem p)
  let b := exec1 (.test 0) l
  have first : XSteps body 0 t 5 b 5 := by
    refine .step (i := .leaS 14 15 7) (pc' := 1) rfl rfl ?_
    rw [exec1, e.base, Nat.zero_add]
    refine .step (i := .st 14 2) (pc' := 2) rfl rfl ?_
    rw [store t 2 c e.current, set_r, ite_eq_right (by decide : (2:Nat) ≠ 14)]
    change XSteps body 2 u 5 b 3
    refine .step (i := .leaS 14 15 6) (pc' := 3) rfl rfl ?_
    rw [exec1, show u.r 15 = 0 from e.base, Nat.zero_add]
    refine .step (i := .ld 0 14) (pc' := 4) rfl rfl ?_
    have read : u.m.mem p = t.m.mem p := ite_eq_right (by unfold p c; have := e.sep; omega)
    rw [show 8 * u.r 6 = p by rfl, load u p e.peer, read]
    exact .step (i := .test 0) (pc' := 5) rfl rfl .refl
  have flag : b.zf = decide (t.m.mem p = 0) := by
    change decide (l.r 0 = 0) = _
    simp [l]
  have last (r : Nat) : exec1 (.st 14 r) (exec1 (.leaS 14 15 1) b) =
      put (touch (b.set 14 d) d) d ((b.set 14 d).r r) := by
    rw [exec1, show b.r 15 = 0 from e.base, Nat.zero_add]
    exact store b r d e.result
  unfold ticks
  split <;> rename_i h
  · have j : next (.jz 4) 5 b = some 9 := by simp [next, flag, p, h]
    have tail : XSteps body 5 b 11 _ 3 := XSteps.step (i := .jz 4) rfl j
      (.step (i := .leaS 14 15 1) (pc' := 10) rfl rfl
        (.step (i := .st 14 2) rfl rfl .refl))
    refine ⟨_, first.trans tail, ?_, ?_⟩
    change (exec1 (.st 14 2) (exec1 (.leaS 14 15 1) b)).m.mem = _
    rw [last, writes, pick, ite_eq_left h]
    rfl
    change Preserved t (exec1 (.st 14 2) (exec1 (.leaS 14 15 1) b))
    rw [last]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · have j : next (.jz 4) 5 b = some 6 := by simp [next, flag, p, h]
    have tail : XSteps body 5 b 11 _ 4 := XSteps.step (i := .jz 4) rfl j
      (.step (i := .leaS 14 15 1) (pc' := 7) rfl rfl
        (.step (i := .st 14 0) (pc' := 8) rfl rfl
          (.step (i := .jmp 3) rfl rfl .refl)))
    refine ⟨_, first.trans tail, ?_, ?_⟩
    change (exec1 (.st 14 0) (exec1 (.leaS 14 15 1) b)).m.mem = _
    rw [last, writes, pick, ite_eq_right h]
    rfl
    change Preserved t (exec1 (.st 14 0) (exec1 (.leaS 14 15 1) b))
    rw [last]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Exact ordered physical updates and their word-indexed boot specification.
The zero path takes eight steps, the nonzero path nine, ending past the body. -/
theorem execute {t : XSt} (e : Entry t) :
    ∃ v, XSteps body 0 t 11 v (ticks (t.m.mem (8*t.r 6))) ∧
      v.m.mem = writes t ∧ footprint (view t) (view v) ∧
      ∀ a, a ≠ 8*t.r 7 → a ≠ 8*t.r 1 → v.m.mem a = t.m.mem a := by
  obtain ⟨v, steps, mem, _⟩ := run e
  refine ⟨v, steps, mem, ?_, ?_⟩
  · funext j
    change v.m.mem (8*j) = upd (upd (view t).mem (t.r 7) (t.r 2)) (t.r 1)
      (pick (t.r 2) (t.m.mem (8*t.r 6))) j
    have scale (x y : Nat) : 8*x = 8*y ↔ x = y := by omega
    simp [mem, writes, X86.upd, upd, view, scale]
  · intro a hc hd
    simp [mem, writes, X86.upd, hc, hd]

/-! A witness, not an assumption about firmware: start with empty TLB and PSC,
CR3 at 0x1000, supervisor writable 2 MiB identity leaf (A and D set).
Three ordinary loads warm the relevant 4 KiB pieces. R8..R10 hold byte
addresses for warmup, distinct from the dispatcher arguments. -/
def cold : XSt :=
  { m := {
      reg := fun r => match r with
        | 7 => 0x109000 / 8
        | 6 => 0x113000 / 8
        | 1 => 0x101130 / 8
        | 8 => 0x109000
        | 9 => 0x113000
        | 10 => 0x101130
        | _ => 0
      mem := fun a => if a = 0x1000 then 0x2023 else if a = 0x2000 then 0x3023
        else if a = 0x3000 then 0xe3 else 0
      cr3 := 0x1000
      tlb := fun _ _ => none
      btb := fun _ => none
      specCtrl := 0 } }

def warm :=
  exec1 (.ld 0 10) (exec1 (.ld 0 9) (exec1 (.ld 0 8) cold))

private theorem filled :
    let t := warm
    t.r 15 = 0 ∧ t.r 7 = 0x109000 / 8 ∧ t.r 6 = 0x113000 / 8 ∧
    t.r 1 = 0x101130 / 8 ∧ t.m.cpl = 0 ∧
    X86.look t.m.tlb (X86.pcid t.m) (X86.vpn 0x109000) = some 0x109042 ∧
    X86.look t.m.tlb (X86.pcid t.m) (X86.vpn 0x113000) = some 0x113042 ∧
    X86.look t.m.tlb (X86.pcid t.m) (X86.vpn 0x101130) = some 0x101042 := by
  decide +kernel

/-- After warming, initialize the peer by a machine store and set RDX. -/
def ready (t : XSt) (resume peer : Nat) :=
  (exec1 (.st 14 0) ((t.set 0 peer).set 14 0x113000)).set 2 resume

private theorem initialized (t : XSt) (resume peer : Nat)
    (base : t.r 15 = 0) (cur : t.r 7 = 0x109000 / 8) (other : t.r 6 = 0x113000 / 8)
    (dest : t.r 1 = 0x101130 / 8) (priv : t.m.cpl = 0)
    (hc : X86.look t.m.tlb (X86.pcid t.m) (X86.vpn 0x109000) = some 0x109042)
    (hp : X86.look t.m.tlb (X86.pcid t.m) (X86.vpn 0x113000) = some 0x113042)
    (hd : X86.look t.m.tlb (X86.pcid t.m) (X86.vpn 0x101130) = some 0x101042) :
    let u := ready t resume peer
    Entry u ∧ u.r 7 = 0x109000 / 8 ∧ u.r 6 = 0x113000 / 8 ∧
      u.r 1 = 0x101130 / 8 ∧ u.r 2 = resume ∧ u.m.mem (8*u.r 6) = peer := by
  have perm (w : Bool) : X86.allowed t.m w true false 0 = true := by
    simp [X86.allowed, priv]
  have hpw : Hit t.m 0x113000 true := ⟨by decide, _, hp, rfl, perm true, rfl⟩
  unfold ready
  rw [store (t.set 0 peer) 0 0x113000 hpw]
  intro u
  refine ⟨⟨base, ?_, ?_, ?_, ?_⟩, cur, other, dest, rfl, ?_⟩
  · change t.r 6 ≠ t.r 7
    rw [cur, other]; decide
  · rw [show u.r 7 = _ from cur]
    exact ⟨by decide, _, hc, rfl, perm true, rfl⟩
  · rw [show u.r 6 = _ from other]
    exact ⟨by decide, _, hp, rfl, perm false, rfl⟩
  · rw [show u.r 1 = _ from dest]
    exact ⟨by decide, _, hd, rfl, perm true, rfl⟩
  · rw [show u.r 6 = _ from other]
    rfl

theorem reachable (resume peer : Nat) :
    let u := ready warm resume peer
    Entry u ∧ u.r 7 = 0x109000 / 8 ∧ u.r 6 = 0x113000 / 8 ∧
      u.r 1 = 0x101130 / 8 ∧ u.r 2 = resume ∧ u.m.mem (8*u.r 6) = peer := by
  obtain ⟨b, c, p, d, priv, hc, hp, hd⟩ := filled
  exact initialized warm resume peer b c p d priv hc hp hd

/-- The paired layout, with either peer value and no remaining hypotheses. -/
theorem paired (resume peer : Nat) :
    let t := ready warm resume peer
    ∃ v, XSteps body 0 t 11 v (if peer = 0 then 8 else 9) ∧
      footprint (view t) (view v) ∧
      v.m.mem = X86.upd (X86.upd t.m.mem 0x109000 resume) 0x101130 (pick resume peer) := by
  intro t
  obtain ⟨entry, cur, _, dest, token, read⟩ := reachable resume peer
  obtain ⟨v, steps, mem, spec, _⟩ := execute entry
  rw [read] at steps
  rw [writes, read, cur, dest, token] at mem
  exact ⟨v, steps, spec, mem⟩

end FormLang.Backend.X64.Dispatch.Low
