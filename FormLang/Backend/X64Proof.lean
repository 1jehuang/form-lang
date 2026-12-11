import FormLang.Backend.X64
import FormLang.X86

/-!
# Correctness of the x86-64 lowering (G1)

A semantics for the x86-64 subset `XInstr` over the existing `X86.MSt`, and a proof
that `lowerA` preserves `Isa` semantics with an exact retired-instruction count.

## Model

* `movI`, `lea`, `ld`, `st` are *defined* as `X86.step` of `X86.Insn.mov / add / ld / st`
  on the `X86.MSt` component. In particular loads and stores go through
  `X86.xlate`; the Isa window lies in the kernel direct map (`KBASE ≤ gp + 8 a`), so
  virtual address `va` is physical `va - KBASE` and the TLB, paging-structure caches
  and data cache are untouched.
* The register, flag and control instructions the `X86` model lacks (`lea` with
  scaled index, `mov r,r`, `xor`, `sub`, `cmovb`, `test`, `jz`, `jmp`, `push`, `pop`,
  `ret`) are given their SDM effect on the 64-bit GPRs and on `CF`/`ZF` (the only
  flags read). `X86` register values are unbounded naturals, like its `add`; `sub`
  wraps mod `2^64`.
* Branch offsets count instructions; the byte encoders in `X64` are trusted.

## Side conditions (`Safe`)

An Isa `add` must not reach `2^64` (`lea` wraps). An Isa `ld`/`st` address `a` must be
in the window `Win`: `KBASE ≤ gp + 8 a < 2^64` and its physical quadword outside
the reserved frame `F` (used by the ABI wrapper for its save area).
-/

set_option linter.deprecated false

namespace FormLang.Backend.X64
open Isa

scoped notation "W" => 18446744073709551616

def wr (z : Int) : Nat := (z % W).toNat

structure XSt where
  m : X86.MSt
  cf : Bool := false
  zf : Bool := false
  df : Bool := false

def XSt.r (t : XSt) (q : Nat) : Nat := t.m.reg q
def XSt.set (t : XSt) (q v : Nat) : XSt := { t with m := { t.m with reg := X86.upd t.m.reg q v } }
def x86 (i : X86.Insn) (t : XSt) : XSt := { t with m := (X86.step i t.m).1 }

def exec1 : XInstr → XSt → XSt
  | .movI rd n, t => x86 (.mov rd n) t
  | .lea rd a b, t => x86 (.add rd a b) t
  | .leaS rd b i, t => t.set rd (t.r b + 8 * t.r i)
  | .ld rd ra, t => x86 (.ld rd ra) t
  | .st ra rs, t => x86 (.st ra rs) t
  | .movR rd rs, t => t.set rd (t.r rs)
  | .zero rd, t => { t.set rd 0 with cf := false, zf := true }
  | .subR rd rs, t =>
    { t.set rd (wr ((t.r rd : Int) - t.r rs)) with
      cf := decide (t.r rd < t.r rs), zf := decide (wr ((t.r rd : Int) - t.r rs) = 0) }
  | .cmovb rd rs, t => if t.cf then t.set rd (t.r rs) else t
  | .test r, t => { t with cf := false, zf := decide (t.r r = 0) }
  | .push r, t => x86 (.st RSP r) (t.set RSP (t.r RSP - 8))
  | .pop r, t => (x86 (.ld r RSP) t).set RSP (t.r RSP + 8)
  | .ret, t => t.set RSP (t.r RSP + 8)
  | .jz _, t | .jmp _, t => t

/-- Next pc; `ret` leaves the code image (`none`). -/
def next : XInstr → Int → XSt → Option Int
  | .jz o, pc, t => some (if t.zf then pc + o else pc + 1)
  | .jmp o, pc, _ => some (pc + o)
  | .ret, _, _ => none
  | _, pc, _ => some (pc + 1)

def fetchX (P : List XInstr) (pc : Int) : Option XInstr :=
  if 0 ≤ pc then P[pc.toNat]? else none

/-- Execution; the `Nat` counts retired instructions. -/
inductive XSteps (P : List XInstr) : Int → XSt → Int → XSt → Nat → Prop where
  | refl {pc t} : XSteps P pc t pc t 0
  | step {pc t i pc' pc'' t'' n} : fetchX P pc = some i → next i pc t = some pc' →
      XSteps P pc' (exec1 i t) pc'' t'' n → XSteps P pc t pc'' t'' (n + 1)

theorem XSteps.trans {P : List XInstr} {a b c : Int} {t1 t2 t3 : XSt} {n m : Nat}
    (h1 : XSteps P a t1 b t2 n) (h2 : XSteps P b t2 c t3 m) : XSteps P a t1 c t3 (n + m) := by
  induction h1 with
  | refl => simpa using h2
  | step hf hn _ ih => rw [Nat.add_right_comm]; exact .step hf hn (ih h2)

theorem XSteps.one {P : List XInstr} {pc pc' : Int} {t : XSt} {i : XInstr}
    (hf : fetchX P pc = some i) (hn : next i pc t = some pc') : XSteps P pc t pc' (exec1 i t) 1 :=
  .step hf hn .refl

/-- Code placed after a prefix `Q` runs the same (all control transfer is relative). -/
theorem XSteps.shift {P : List XInstr} (Q : List XInstr) {a b : Int} {t t' : XSt} {n : Nat}
    (h : XSteps P a t b t' n) : XSteps (Q ++ P) (Q.length + a) t (Q.length + b) t' n := by
  induction h with
  | refl => exact .refl
  | @step pc t i pc' pc'' t'' n hf hn _ ih =>
    have ha : 0 ≤ pc := by unfold fetchX at hf; split at hf <;> simp_all
    have hf' : fetchX (Q ++ P) (Q.length + pc) = some i := by
      unfold fetchX at hf ⊢
      rw [if_pos ha] at hf; rw [if_pos (by omega)]
      rw [show (Q.length + pc).toNat = Q.length + pc.toNat by omega,
        List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; exact hf
    have hn' : next i (Q.length + pc) t = some (Q.length + pc') := by
      cases i <;> simp only [next] at hn ⊢ <;> (try cases hn) <;> (try split) <;> (try simp) <;> omega
    exact .step hf' hn' ih

/-! ## State lemmas -/

@[simp] theorem set_r (t : XSt) (q v p : Nat) : (t.set q v).r p = if p = q then v else t.r p := by
  simp [XSt.set, XSt.r, X86.upd]
@[simp] theorem set_mem (t : XSt) (q v : Nat) : (t.set q v).m.mem = t.m.mem := rfl
@[simp] theorem set_cf (t : XSt) (q v : Nat) : (t.set q v).cf = t.cf := rfl
@[simp] theorem set_zf (t : XSt) (q v : Nat) : (t.set q v).zf = t.zf := rfl
@[simp] theorem set_df (t : XSt) (q v : Nat) : (t.set q v).df = t.df := rfl

theorem x86_mov (rd n : Nat) (t : XSt) : x86 (.mov rd n) t = t.set rd n := rfl
theorem x86_add (rd a b : Nat) (t : XSt) : x86 (.add rd a b) t = t.set rd (t.r a + t.r b) := rfl

/-- `X86.step` load in the direct map: a register write, nothing else. -/
theorem x86_ld {rd ra : Nat} {t : XSt} (h : X86.KBASE ≤ t.r ra) :
    x86 (.ld rd ra) t = t.set rd (t.m.mem (t.r ra - X86.KBASE)) := by
  simp only [XSt.r] at h
  simp [x86, XSt.set, X86.step, X86.xlate, X86.fillPsc, X86.dcAcc, XSt.r, h]

def XSt.setM (t : XSt) (p v : Nat) : XSt := { t with m := { t.m with mem := X86.upd t.m.mem p v } }

@[simp] theorem setM_r (t : XSt) (p v q : Nat) : (t.setM p v).r q = t.r q := rfl
@[simp] theorem setM_mem (t : XSt) (p v : Nat) : (t.setM p v).m.mem = X86.upd t.m.mem p v := rfl
@[simp] theorem setM_cf (t : XSt) (p v : Nat) : (t.setM p v).cf = t.cf := rfl
@[simp] theorem setM_df (t : XSt) (p v : Nat) : (t.setM p v).df = t.df := rfl

/-- `X86.step` store in the direct map: one memory word, nothing else. -/
theorem x86_st {ra rs : Nat} {t : XSt} (h : X86.KBASE ≤ t.r ra) :
    x86 (.st ra rs) t = t.setM (t.r ra - X86.KBASE) (t.r rs) := by
  simp only [XSt.r] at h
  simp [x86, XSt.setM, X86.step, X86.xlate, X86.fillPsc, X86.dcAcc, XSt.r, h]

/-! ## Register homes -/

theorem homeO_ne {r q : Nat} (h : homeO r = some q) :
    q < 16 ∧ q ≠ RSP ∧ q ≠ U ∧ q ≠ T ∧ q ≠ GP := by
  unfold homeO at h; split at h <;> first | (cases h; decide) | cases h

theorem homeO_inj {r r' q : Nat} (h : homeO r = some q) (h' : homeO r' = some q) : r = r' := by
  unfold homeO at h h'; split at h <;> split at h' <;> (try cases h) <;> (try cases h') <;> rfl

theorem home_ok {r q : Nat} (h : home r = .ok q) : homeO r = some q := by
  unfold home at h; split at h <;> simp_all

/-! ## Shape of lowered instructions -/

macro "lowerB_tac" : tactic => `(tactic| (simp_all [lowerB, home, throw, throwThe,
  MonadExceptOf.throw, bind, Except.bind, Functor.map, Except.map, pure, Except.pure, W64]))

theorem lowerB_li {rd n : Nat} {L : List XInstr} (h : lowerB (.li rd n) = .ok L) :
    n < W ∧ ∃ q, homeO rd = some q ∧ L = [.movI q n] := by
  cases h1 : homeO rd <;> by_cases hn : W ≤ n <;> lowerB_tac

theorem lowerB_add {rd a b : Nat} {L : List XInstr} (h : lowerB (.add rd a b) = .ok L) :
    ∃ qd qa qb, homeO rd = some qd ∧ homeO a = some qa ∧ homeO b = some qb ∧
      L = [.lea qd qa qb] := by
  cases h1 : homeO rd <;> cases h2 : homeO a <;> cases h3 : homeO b <;> lowerB_tac

theorem lowerB_sub {rd a b : Nat} {L : List XInstr} (h : lowerB (.sub rd a b) = .ok L) :
    ∃ qd qa qb, homeO rd = some qd ∧ homeO a = some qa ∧ homeO b = some qb ∧
      L = [.movR T qa, .zero U, .subR T qb, .cmovb T U, .movR qd T] := by
  cases h1 : homeO rd <;> cases h2 : homeO a <;> cases h3 : homeO b <;> lowerB_tac

theorem lowerB_ld {rd ra : Nat} {L : List XInstr} (h : lowerB (.ld rd ra) = .ok L) :
    ∃ qd qa, homeO rd = some qd ∧ homeO ra = some qa ∧ L = [.leaS T GP qa, .ld qd T] := by
  cases h1 : homeO rd <;> cases h2 : homeO ra <;> lowerB_tac

theorem lowerB_st {ra rs : Nat} {L : List XInstr} (h : lowerB (.st ra rs) = .ok L) :
    ∃ qa qs, homeO ra = some qa ∧ homeO rs = some qs ∧ L = [.leaS T GP qa, .st T qs] := by
  cases h1 : homeO ra <;> cases h2 : homeO rs <;> lowerB_tac

theorem lowerB_fence {L : List XInstr} (h : lowerB .fence = .ok L) : False := by lowerB_tac

/-! ## Straight-line code -/

def isSeq : XInstr → Bool
  | .jz _ | .jmp _ | .ret => false
  | _ => true

def execL (L : List XInstr) (t : XSt) : XSt := L.foldl (fun t i => exec1 i t) t

theorem next_seq {i : XInstr} (h : isSeq i = true) (pc : Int) (t : XSt) :
    next i pc t = some (pc + 1) := by
  cases i <;> simp_all [isSeq, next]

theorem run_seq (P post : List XInstr) : ∀ (L pre : List XInstr) (t : XSt),
    P = pre ++ L ++ post → (∀ i ∈ L, isSeq i = true) →
    XSteps P pre.length t (pre.length + L.length) (execL L t) L.length
  | [], pre, t, _, _ => by simpa [execL] using XSteps.refl
  | i :: L, pre, t, hP, hs => by
    have h1 : fetchX P pre.length = some i := by
      rw [hP]; simp [fetchX]
    have ih := run_seq P post L (pre ++ [i]) (exec1 i t) (by simp [hP])
      (fun j hj => hs j (by simp [hj]))
    simp only [List.length_append, List.length_singleton] at ih
    have := XSteps.step h1 (next_seq (hs i (by simp)) _ t) ih
    have e : ((pre.length + 1 : Nat) : Int) + (L.length : Int) =
        (pre.length : Int) + ((i :: L).length : Nat) := by simp; omega
    rw [e] at this
    simpa [execL] using this

/-! ## State relation -/

/-- Placement of the Isa machine: memory base `gp` (in `r15`), stack pointer `sp`
(never written by lowered code), a reserved physical frame `F` with contents `m0`
(the wrapper's save area; Isa accesses must avoid it). -/
structure Env where
  gp : Nat
  sp : Nat
  F : Nat → Prop
  m0 : Nat → Nat

/-- Isa word `a` is addressable: direct map, 64-bit, outside the frame. -/
def Win (E : Env) (a : Nat) : Prop :=
  X86.KBASE ≤ E.gp + 8 * a ∧ E.gp + 8 * a < W ∧ ¬ E.F (E.gp + 8 * a - X86.KBASE)

structure Rel (E : Env) (s : MSt) (t : XSt) : Prop where
  gpx : t.r GP = E.gp
  rsp : t.r RSP = E.sp
  reg : ∀ r q, homeO r = some q → t.r q = s.regs r
  word : ∀ r q, homeO r = some q → s.regs r < W
  mem : ∀ a, Win E a → t.m.mem (E.gp + 8 * a - X86.KBASE) = s.mem a
  mword : ∀ a, Win E a → s.mem a < W
  frame : ∀ p, E.F p → t.m.mem p = E.m0 p

/-- Run-time side conditions of one Isa step. -/
def Safe (E : Env) : Instr → MSt → Prop
  | .basic (.add _ a b), s => s.regs a + s.regs b < W
  | .basic (.ld _ ra), s => Win E (s.regs ra)
  | .basic (.st ra _), s => Win E (s.regs ra)
  | _, _ => True

theorem Rel.set {E s t} (h : Rel E s t) {rd q v : Nat} (hq : homeO rd = some q) (hv : v < W) :
    Rel E { s with regs := upd s.regs rd v } (t.set q v) := by
  obtain ⟨_, h4, h13, h14, h15⟩ := homeO_ne hq
  refine ⟨?_, ?_, ?_, ?_, h.mem, h.mword, h.frame⟩
  · have : GP ≠ q := fun e => h15 e.symm
    simp [this, h.gpx]
  · have : RSP ≠ q := fun e => h4 e.symm
    simp [this, h.rsp]
  · intro r q' hr'
    simp only [set_r, upd]
    by_cases e : r = rd
    · subst e; rw [hr'] at hq; cases hq; simp
    · have : q' ≠ q := fun e' => e (homeO_inj hr' (e' ▸ hq))
      simp [this, e, h.reg r q' hr']
  · intro r q' hr'; simp only [upd]; split
    · exact hv
    · exact h.word r q' hr'

theorem Rel.congr {E s t t'} (h : Rel E s t) (hx : ∀ q, q ≠ U → q ≠ T → t'.r q = t.r q)
    (hm : t'.m.mem = t.m.mem) : Rel E s t' := by
  refine ⟨?_, ?_, ?_, h.word, ?_, h.mword, ?_⟩
  · rw [hx _ (by decide) (by decide), h.gpx]
  · rw [hx _ (by decide) (by decide), h.rsp]
  · intro r q hr; obtain ⟨_, _, h13, h14, _⟩ := homeO_ne hr; rw [hx q h13 h14, h.reg r q hr]
  · intro a ha; rw [hm, h.mem a ha]
  · intro p hp; rw [hm, h.frame p hp]

theorem wr_nat {n : Nat} (h : n < W) : wr n = n := by unfold wr; omega

theorem sim_basic {E : Env} {b : Basic} {L : List XInstr} {s : MSt} {t : XSt}
    (hL : lowerB b = .ok L) (hR : Rel E s t) (hs : Safe E (.basic b) s) :
    Rel E (execB b s) (execL L t) ∧ ∀ i ∈ L, isSeq i = true := by
  cases b with
  | li rd n =>
    obtain ⟨hn, q, hq, rfl⟩ := lowerB_li hL
    refine ⟨?_, by simp [isSeq]⟩
    simp only [execL, List.foldl_cons, List.foldl_nil, exec1, x86_mov, execB]
    exact hR.set hq hn
  | add rd a b =>
    obtain ⟨qd, qa, qb, hd, ha, hb, rfl⟩ := lowerB_add hL
    simp only [Safe] at hs
    refine ⟨?_, by simp [isSeq]⟩
    simp only [execL, List.foldl_cons, List.foldl_nil, exec1, x86_add, execB,
      hR.reg a qa ha, hR.reg b qb hb]
    exact hR.set hd hs
  | sub rd a b =>
    obtain ⟨qd, qa, qb, hd, ha, hb, rfl⟩ := lowerB_sub hL
    refine ⟨?_, by simp [isSeq]⟩
    have wa := hR.word a qa ha; have wb := hR.word b qb hb
    obtain ⟨_, _, a13, a14, _⟩ := homeO_ne ha
    obtain ⟨_, _, b13, b14, _⟩ := homeO_ne hb
    obtain ⟨_, _, d13, d14, _⟩ := homeO_ne hd
    have hv : s.regs a - s.regs b < W := by omega
    have ra := hR.reg a qa ha; have rb := hR.reg b qb hb
    simp only [XSt.r] at ra rb
    simp only [U, T] at a13 a14 b13 b14 d13 d14
    have e1 : ¬ s.regs a < s.regs b → wr ((s.regs a : Int) - s.regs b) = s.regs a - s.regs b := by
      intro _; unfold wr; omega
    refine (hR.set hd hv).congr ?_ ?_
    all_goals by_cases lt : s.regs a < s.regs b
    all_goals simp [execL, exec1, XSt.r, XSt.set, X86.upd, U, T, a14, b14, b13, ra, rb, lt, e1, execB]
    all_goals first | done | (intro q h13 h14; by_cases e : q = qd <;> simp [e, h13, h14] <;> omega)
  | ld rd ra =>
    obtain ⟨qd, qa, hd, ha, rfl⟩ := lowerB_ld hL
    simp only [Safe] at hs
    refine ⟨?_, by simp [isSeq]⟩
    obtain ⟨_, _, _, a14, a15⟩ := homeO_ne ha
    obtain ⟨_, _, d13, d14, _⟩ := homeO_ne hd
    have hT : (exec1 (.leaS T GP qa) t).r T = E.gp + 8 * s.regs ra := by
      simp [exec1, hR.gpx, hR.reg ra qa ha]
    have hk : X86.KBASE ≤ (exec1 (.leaS T GP qa) t).r T := by rw [hT]; exact hs.1
    simp only [execL, List.foldl_cons, List.foldl_nil]
    rw [show exec1 (.ld qd T) _ = _ from x86_ld hk, hT]
    simp only [execB]
    refine (hR.set hd (hR.mword _ hs)).congr ?_ (by simp [exec1])
    intro q q13 q14
    simp only [set_r, exec1]
    split
    · simp [hR.mem _ hs]
    · simp_all [T]
  | st ra rs =>
    obtain ⟨qa, qs, ha, hs', rfl⟩ := lowerB_st hL
    simp only [Safe] at hs
    refine ⟨?_, by simp [isSeq]⟩
    obtain ⟨_, _, _, a14, a15⟩ := homeO_ne ha
    obtain ⟨_, _, _, s14, _⟩ := homeO_ne hs'
    have hT : (exec1 (.leaS T GP qa) t).r T = E.gp + 8 * s.regs ra := by
      simp [exec1, hR.gpx, hR.reg ra qa ha]
    have hk : X86.KBASE ≤ (exec1 (.leaS T GP qa) t).r T := by rw [hT]; exact hs.1
    simp only [execL, List.foldl_cons, List.foldl_nil]
    rw [show exec1 (.st T qs) _ = _ from x86_st hk, hT]
    have hrs : (exec1 (.leaS T GP qa) t).r qs = s.regs rs := by
      simp [exec1, T] at *; simp [s14, hR.reg rs qs hs']
    rw [hrs]
    simp only [execB]
    have room := hs.2.1
    refine ⟨?_, ?_, ?_, hR.word, ?_, ?_, ?_⟩
    · simp [exec1, T, GP]; exact hR.gpx
    · simp [exec1, T, RSP]; exact hR.rsp
    · intro r q hr; obtain ⟨_, _, _, q14, _⟩ := homeO_ne hr
      simp [exec1, T] at *; simp [q14, hR.reg r q hr]
    · intro a ha'
      simp only [setM_mem, X86.upd, upd]
      by_cases e : a = s.regs ra
      · subst e; simp
      · have room' := ha'.2.1; have k1 := ha'.1; have k2 := hs.1
        rw [if_neg (by omega), if_neg e]; simp [exec1, hR.mem a ha']
    · intro a ha'; simp only [upd]; split
      · exact hR.word rs qs hs'
      · exact hR.mword a ha'
    · intro p hp
      simp only [setM_mem, X86.upd]
      rw [if_neg (fun e => hs.2.2 (by rw [← e]; exact hp))]; simp [exec1, hR.frame p hp]
  | fence => exact (lowerB_fence hL).elim

/-! ## Code layout -/

theorem tgt_ok {C : List Instr} {pc : Nat} {d o : Int} (h : tgt C pc d = .ok o) :
    0 ≤ (pc : Int) + d ∧ (pc : Int) + d ≤ C.length ∧
      o = (start C ((pc : Int) + d).toNat : Int) - start C pc := by
  unfold tgt at h; dsimp only at h; split at h
  · cases h
  · rename_i hc; simp at h; refine ⟨by omega, by omega, h.symm⟩

theorem lowerI_bz {C : List Instr} {pc r : Nat} {d : Int} {b : List XInstr}
    (h : lowerI C pc (.bz r d) = .ok b) :
    ∃ q o, homeO r = some q ∧ tgt C pc d = .ok o ∧ b = [.test q, .jz (o - 1)] := by
  unfold lowerI at h
  cases hq : homeO r <;> cases ht : tgt C pc d <;>
    simp_all [home, bind, Except.bind, pure, Except.pure]

theorem lowerI_jmp {C : List Instr} {pc : Nat} {d : Int} {b : List XInstr}
    (h : lowerI C pc (.jmp d) = .ok b) : ∃ o, tgt C pc d = .ok o ∧ b = [.jmp o] := by
  unfold lowerI at h
  cases ht : tgt C pc d <;> simp_all [bind, Except.bind, pure, Except.pure]

theorem lowerI_len {C : List Instr} {pc : Nat} {i : Instr} {b : List XInstr}
    (h : lowerI C pc i = .ok b) : b.length = xLen i := by
  cases i with
  | basic bb => simp only [lowerI] at h; simp [xLen, h]
  | bz r d => obtain ⟨_, o, _, _, rfl⟩ := lowerI_bz h; rfl
  | jmp d => obtain ⟨o, _, rfl⟩ := lowerI_jmp h; rfl

theorem lowerFrom_layout (C : List Instr) (tail : List XInstr) :
    ∀ (L : List Instr) (k : Nat) (P : List XInstr), lowerFrom C tail k L = .ok P →
    (∀ j (hj : j < L.length), ∃ b pre post, lowerI C (k + j) L[j] = .ok b ∧
      P = pre ++ b ++ post ∧ pre.length = ((L.take j).map xLen).sum) ∧
    (∃ pre, P = pre ++ tail ∧ pre.length = (L.map xLen).sum)
  | [], k, P, h => by
    simp [lowerFrom] at h; subst h
    exact ⟨fun j hj => by simp at hj, [], by simp, by simp⟩
  | i :: L, k, P, h => by
    simp only [lowerFrom, bind, Except.bind] at h
    split at h; · cases h
    rename_i b0 hb0
    split at h; · cases h
    rename_i R hR
    simp [pure, Except.pure] at h; subst h
    have hl := lowerI_len hb0
    obtain ⟨ih1, ih2⟩ := lowerFrom_layout C tail L (k + 1) R hR
    refine ⟨?_, ?_⟩
    · intro j hj
      cases j with
      | zero => exact ⟨b0, [], R, by simpa using hb0, by simp, by simp⟩
      | succ j =>
        obtain ⟨b, pre, post, h1, h2, h3⟩ := ih1 j (by simp at hj; omega)
        refine ⟨b, b0 ++ pre, post, ?_, by simp [h2], ?_⟩
        · simpa [Nat.add_assoc, Nat.add_comm 1 j] using h1
        · simp [h3, hl]
    · obtain ⟨pre, h1, h2⟩ := ih2
      exact ⟨b0 ++ pre, by simp [h1], by simp [h2, hl]⟩

theorem start_succ (C : List Instr) {k : Nat} (hk : k < C.length) :
    start C (k + 1) = start C k + xLen C[k] := by
  unfold start; rw [List.take_add_one, List.getElem?_eq_getElem hk]
  simp only [Option.toList, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Nat.add_zero]

theorem start_len (C : List Instr) : start C C.length = (C.map xLen).sum := by
  unfold start; rw [List.take_of_length_le (Nat.le_refl _)]

/-! ## Whole-program simulation -/

/-- A safe Isa run that also counts the x86 instructions its lowering retires. -/
inductive SRun (C : List Instr) (E : Env) : Int → MSt → Int → MSt → Cost Res → Nat → Prop where
  | refl {pc s} : SRun C E pc s pc s 0 0
  | step {pc s i pc' s' c pc'' s'' c' n} :
      fetch C pc = some i → stepI i pc s = (pc', s', c) → Safe E i s →
      SRun C E pc' s' pc'' s'' c' n → SRun C E pc s pc'' s'' (c + c') (xLen i + n)

theorem SRun.toSteps {C E a s b s' c n} (h : SRun C E a s b s' c n) : Steps C a s b s' c := by
  induction h with
  | refl => exact .refl
  | step hf hs _ _ ih => exact .step hf hs ih

/-- **Simulation.** A safe Isa run of `C` from `pc` to `pc'` is matched by an x86 run of
the lowering from `start C pc` to `start C pc'` retiring exactly `n` instructions
(the sum of `xLen` over the executed Isa instructions), preserving `Rel`. -/
theorem sim {C : List Instr} {tail P : List XInstr} {E : Env} (hP : lowerA C tail = .ok P)
    {pc pc' : Int} {s s' : MSt} {c : Cost Res} {n : Nat} (h : SRun C E pc s pc' s' c n) :
    ∀ t, 0 ≤ pc → pc ≤ C.length → Rel E s t →
    ∃ t', XSteps P (start C pc.toNat) t (start C pc'.toNat) t' n ∧ Rel E s' t' ∧
      0 ≤ pc' ∧ pc' ≤ C.length := by
  have lay := (lowerFrom_layout C tail C 0 P hP).1
  induction h with
  | refl => intro t h0 h1 hR; exact ⟨t, .refl, hR, h0, h1⟩
  | @step pc s i pc' s' c pc'' s'' c' n hf hst hsafe _ ih =>
    intro t h0 _ hR
    simp only [fetch, h0, if_true] at hf
    have hk : pc.toNat < C.length := by
      rcases Nat.lt_or_ge pc.toNat C.length with h | h
      · exact h
      · rw [List.getElem?_eq_none h] at hf; cases hf
    have hi : C[pc.toNat] = i := by rw [List.getElem?_eq_getElem hk] at hf; simpa using hf
    obtain ⟨b, pre, post, hb, hPb, hpre⟩ := lay pc.toNat hk
    simp only [Nat.zero_add, hi] at hb
    have hpre' : pre.length = start C pc.toNat := hpre
    have hs1 := start_succ C hk
    rw [hi] at hs1
    cases i with
    | basic bb =>
      simp only [stepI, Prod.mk.injEq] at hst
      obtain ⟨rfl, rfl, rfl⟩ := hst
      simp only [lowerI] at hb
      obtain ⟨R1, hseq⟩ := sim_basic hb hR hsafe
      have r1 := run_seq P post b pre t (by simp [hPb]) hseq
      obtain ⟨t', r2, R2, h2⟩ := ih (execL b t) (by omega) (by omega) R1
      have hl := lowerI_len (C := C) (pc := pc.toNat) (i := .basic bb) hb
      have e1 : ((pre.length : Int) + (b.length : Int)) = ((start C (pc + 1).toNat : Nat) : Int) := by
        rw [show (pc + 1).toNat = pc.toNat + 1 by omega, hs1, hpre', hl]; omega
      rw [e1] at r1
      have := r1.trans r2
      rw [hpre', hl] at this
      exact ⟨t', this, R2, h2⟩
    | bz r d =>
      obtain ⟨q, o, hq, ho, rfl⟩ := lowerI_bz hb
      obtain ⟨g0, g1, ho'⟩ := tgt_ok ho
      rw [show (pc.toNat : Int) = pc by omega] at g0 g1 ho'
      have hf1 : fetchX P pre.length = some (.test q) := by rw [hPb]; simp [fetchX]
      have hf2 : fetchX P (pre.length + 1) = some (.jz (o - 1)) := by
        rw [hPb]; unfold fetchX
        rw [if_pos (by omega), show ((pre.length : Int) + 1).toNat = pre.length + 1 by omega]
        simp [List.append_assoc, List.getElem?_append_right]
      simp only [stepI, Prod.mk.injEq] at hst
      obtain ⟨rfl, rfl, rfl⟩ := hst
      let t1 := exec1 (.test q) t
      have R1 : Rel E s t1 := hR.congr (fun _ _ _ => rfl) rfl
      have hz1 : t1.zf = decide (s.regs r = 0) := by
        simp [t1, exec1, hR.reg r q hq]
      have r1 := XSteps.one (t := t) hf1 (next_seq rfl _ _)
      have e0 : exec1 (.jz (o - 1)) t1 = t1 := rfl
      by_cases hz : s.regs r = 0
      · simp only [hz, if_true] at ih ⊢
        obtain ⟨t', r2, R2, h2⟩ := ih t1 (by omega) (by omega) R1
        have hn : next (.jz (o - 1)) ((pre.length : Int) + 1) t1 = some (start C (pc + d).toNat) := by
          simp only [next, hz1, hz, decide_true, if_true]; rw [hpre', ho']
          simp; omega
        have := r1.trans ((XSteps.one hf2 hn).trans (e0 ▸ r2))
        rw [hpre'] at this
        exact ⟨t', by rw [show xLen (.bz r d) + n = 1 + (1 + n) by simp [xLen]; omega]; exact this, R2, h2⟩
      · simp only [hz, if_false] at ih ⊢
        obtain ⟨t', r2, R2, h2⟩ := ih t1 (by omega) (by omega) R1
        have hn : next (.jz (o - 1)) ((pre.length : Int) + 1) t1 = some (start C (pc + 1).toNat) := by
          simp only [next, hz1, hz, decide_false]
          rw [show (pc + 1).toNat = pc.toNat + 1 by omega, hs1, hpre']; simp [xLen]; omega
        have := r1.trans ((XSteps.one hf2 hn).trans (e0 ▸ r2))
        rw [hpre'] at this
        exact ⟨t', by rw [show xLen (.bz r d) + n = 1 + (1 + n) by simp [xLen]; omega]; exact this, R2, h2⟩
    | jmp d =>
      obtain ⟨o, ho, rfl⟩ := lowerI_jmp hb
      obtain ⟨g0, g1, ho'⟩ := tgt_ok ho
      rw [show (pc.toNat : Int) = pc by omega] at g0 g1 ho'
      have hf' : fetchX P pre.length = some (.jmp o) := by rw [hPb]; simp [fetchX]
      simp only [stepI, Prod.mk.injEq] at hst
      obtain ⟨rfl, rfl, rfl⟩ := hst
      have e0 : exec1 (.jmp o) t = t := rfl
      obtain ⟨t', r2, R2, h2⟩ := ih t (by omega) (by omega) hR
      have hn : next (.jmp o) pre.length t = some (start C (pc + d).toNat) := by
        simp only [next]; rw [hpre', ho']; simp; omega
      have := (XSteps.one hf' hn).trans (e0 ▸ r2)
      rw [hpre'] at this
      exact ⟨t', by simpa [xLen, Nat.add_comm] using this, R2, h2⟩

/-- The end of the Isa image falls into `tail`. -/
theorem sim_end {C : List Instr} {tail P : List XInstr} (hP : lowerA C tail = .ok P) :
    ∃ pre, P = pre ++ tail ∧ pre.length = start C C.length := by
  obtain ⟨pre, h1, h2⟩ := (lowerFrom_layout C tail C 0 P hP).2
  exact ⟨pre, h1, by rw [start_len, h2]⟩

/-- **`compile_correct` (G1).** A safe Isa run of `C` from 0 to its end is an x86 run of
`lowerA C` from 0 to the final `ret`, retiring exactly `n` instructions (the sum of
`xLen` along the run), ending in a state that represents the Isa result. Data
instructions execute as `X86.step`. -/
theorem compile_correct {C : List Instr} {P : List XInstr} {E : Env} (hP : lowerA C = .ok P)
    {s s' : MSt} {c : Cost Res} {n : Nat} (h : SRun C E 0 s C.length s' c n) {t : XSt}
    (hR : Rel E s t) :
    Steps C 0 s C.length s' c ∧ ∃ t', XSteps P 0 t (start C C.length) t' n ∧ Rel E s' t' ∧
      fetchX P (start C C.length) = some .ret := by
  obtain ⟨t', r, R, -⟩ := sim hP h t (by omega) (by omega) hR
  obtain ⟨pre, h1, h2⟩ := sim_end hP
  refine ⟨h.toSteps, t', by simpa [start] using r, R, ?_⟩
  rw [← h2, h1]; simp [fetchX]

end FormLang.Backend.X64
