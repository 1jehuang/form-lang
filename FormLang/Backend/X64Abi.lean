import FormLang.Backend.X64Proof
import FormLang.Hardware.SysVLeaf

/-!
# SysV ABI wrapper for the x86-64 backend (G2)

`fnCode C base = pro base ++ lowerA C (epi ++ [ret])`: push `rbx rbp r12 r13 r14 r15`,
`movabs r15, base`, the body, pop in reverse, `ret`. This is the code `X64.object`
places in `.text` of the relocatable ELF object.

* `wrapper_correct`: a safe Isa run whose memory accesses avoid the call frame
  (`frame sp`: save slots and return-address slot, `Win`) is matched by a run of
  the whole function to its `ret` retiring exactly `7 + n + 6` instructions, and at
  the `ret` the callee-saved registers and `rsp` equal their entry values, the
  return address is intact, `DF` is unchanged and Isa memory holds the result.
* `wrapper_sysv`: the same, projected onto `Hardware.SysVLeaf.returned` after the
  `ret`.

Preconditions (not checked by the proof): the stack and Isa window are in the
kernel direct map of the `X86` model (`KBASE + 48 ≤ rsp`), register and memory
values are 64-bit, and the Isa run is `Safe`. Not covered: red zone use (none is
made), signals/interrupts, unwinding tables, vector/x87 state (untouched by the
emitted code but not modeled). The byte encoder is proved in `X64Enc`.
-/

set_option linter.deprecated false

namespace FormLang.Backend.X64
open Isa

/-- Premise `t.m.cpl ≠ 3`: the stack is reached through the supervisor-only direct map. -/
theorem push_eq {r : Nat} {t : XSt} (hr : r ≠ RSP) (h : X86.KBASE + 8 ≤ t.r RSP) (hc : t.m.cpl ≠ 3) :
    exec1 (.push r) t = (t.set RSP (t.r RSP - 8)).setM (t.r RSP - 8 - X86.KBASE) (t.r r) := by
  simp only [exec1]
  rw [x86_st (by simp; omega) (by simpa [XSt.set] using hc)]
  simp [hr]

/-- Premise `t.m.cpl ≠ 3`: the stack is reached through the supervisor-only direct map. -/
theorem pop_eq {r : Nat} {t : XSt} (hr : r ≠ RSP) (h : X86.KBASE ≤ t.r RSP) (hc : t.m.cpl ≠ 3) :
    exec1 (.pop r) t = (t.set r (t.m.mem (t.r RSP - X86.KBASE))).set RSP (t.r RSP + 8) := by
  simp only [exec1]
  rw [x86_ld h hc]

@[simp] theorem exec1_df (i : XInstr) (t : XSt) : (exec1 i t).df = t.df := by
  cases i <;> simp [exec1, x86, subLd, subSt] <;> split <;> simp

theorem execL_df (L : List XInstr) (t : XSt) : (execL L t).df = t.df := by
  induction L generalizing t with
  | nil => rfl
  | cons i L ih => simp only [execL, List.foldl_cons] at *; rw [ih]; simp

theorem XSteps.df {P : List XInstr} {a b : Int} {t t' : XSt} {n : Nat} (h : XSteps P a t b t' n) :
    t'.df = t.df := by
  induction h with
  | refl => rfl
  | step _ _ _ ih => rw [ih]; simp

theorem XSteps.cpl {P : List XInstr} {a b : Int} {t t' : XSt} {n : Nat} (h : XSteps P a t b t' n) :
    t'.m.cpl = t.m.cpl := by
  induction h with
  | refl => rfl
  | step _ _ _ ih => rw [ih]; simp

/-- Pushing a register list (in supervisor mode, `t.m.cpl ≠ 3`: the stack is in the
supervisor-only direct map): `rsp` drops by `8 * |L|`, the `k`-th pushed register is at
`rsp - 8 (k+1)`, other registers and memory outside the pushed area are unchanged. -/
theorem pushes : ∀ (L : List Nat) (t : XSt), (∀ r ∈ L, r ≠ RSP) →
    X86.KBASE + 8 * L.length ≤ t.r RSP → t.m.cpl ≠ 3 →
    let t' := execL (L.map .push) t
    (∀ q, t'.r q = if q = RSP then t.r RSP - 8 * L.length else t.r q) ∧
    (∀ k (hk : k < L.length), t'.m.mem (t.r RSP - 8 * (k + 1) - X86.KBASE) = t.r L[k]) ∧
    (∀ p, p < t.r RSP - 8 * L.length - X86.KBASE ∨ t.r RSP - X86.KBASE ≤ p →
      t'.m.mem p = t.m.mem p)
  | [], t, _, _, _ => by simp [execL]
  | r :: L, t, hL, hs, hc => by
    intro t'
    have hr : r ≠ RSP := hL r (by simp)
    simp only [List.length_cons] at hs
    have e : execL ((r :: L).map .push) t = execL (L.map .push) (exec1 (.push r) t) := rfl
    have hp := push_eq (t := t) hr (by omega) hc
    have r4 : (exec1 (.push r) t).r RSP = t.r RSP - 8 := by rw [hp]; simp
    have rq : ∀ q, q ≠ RSP → (exec1 (.push r) t).r q = t.r q := by
      intro q hq; rw [hp]; simp [hq]
    have hm : (exec1 (.push r) t).m.mem = X86.upd t.m.mem (t.r RSP - 8 - X86.KBASE) (t.r r) := by
      rw [hp]; simp
    obtain ⟨i1, i2, i3⟩ := pushes L (exec1 (.push r) t) (fun q hq => hL q (by simp [hq]))
      (by rw [r4]; omega) (by simpa using hc)
    simp only [t', e]
    refine ⟨?_, ?_, ?_⟩
    · intro q; rw [i1, r4]; split
      · simp; omega
      · rename_i hq; exact rq q hq
    · intro k hk
      cases k with
      | zero =>
        rw [i3 _ (by rw [r4]; omega), hm]; simp [X86.upd]
      | succ k =>
        have := i2 k (by simp at hk; omega)
        rw [r4, rq _ (hL _ (by simp))] at this
        rw [show t.r RSP - 8 * (k + 1 + 1) - X86.KBASE = t.r RSP - 8 - 8 * (k + 1) - X86.KBASE by omega]
        simpa using this
    · intro p hp'
      simp only [List.length_cons] at hp'
      rw [i3 _ (by rw [r4]; omega), hm, X86.upd, if_neg (by omega)]

/-- Popping a duplicate-free register list (in supervisor mode, `t.m.cpl ≠ 3`). -/
theorem pops : ∀ (L : List Nat) (t : XSt), (∀ r ∈ L, r ≠ RSP) → L.Nodup →
    X86.KBASE ≤ t.r RSP → t.m.cpl ≠ 3 →
    let t' := execL (L.map .pop) t
    t'.r RSP = t.r RSP + 8 * L.length ∧
    (∀ k (hk : k < L.length), t'.r L[k] = t.m.mem (t.r RSP + 8 * k - X86.KBASE)) ∧
    (∀ q, q ≠ RSP → q ∉ L → t'.r q = t.r q) ∧ t'.m.mem = t.m.mem
  | [], t, _, _, _, _ => by simp [execL]
  | r :: L, t, hL, hnd, hs, hc => by
    intro t'
    have hr : r ≠ RSP := hL r (by simp)
    have e : execL ((r :: L).map .pop) t = execL (L.map .pop) (exec1 (.pop r) t) := rfl
    have hp := pop_eq (t := t) hr hs hc
    have r4 : (exec1 (.pop r) t).r RSP = t.r RSP + 8 := by rw [hp]; simp
    have rr : (exec1 (.pop r) t).r r = t.m.mem (t.r RSP - X86.KBASE) := by rw [hp]; simp [hr]
    have rq : ∀ q, q ≠ RSP → q ≠ r → (exec1 (.pop r) t).r q = t.r q := by
      intro q h1 h2; rw [hp]; simp [h1, h2]
    have hm : (exec1 (.pop r) t).m.mem = t.m.mem := by rw [hp]; simp
    have hnd' := List.nodup_cons.mp hnd
    obtain ⟨i1, i2, i3, i4⟩ := pops L (exec1 (.pop r) t) (fun q hq => hL q (by simp [hq]))
      hnd'.2 (by rw [r4]; omega) (by simpa using hc)
    simp only [t', e]
    refine ⟨by rw [i1, r4, List.length_cons]; omega, ?_, ?_, by rw [i4, hm]⟩
    · intro k hk
      cases k with
      | zero => simp only [List.getElem_cons_zero]; rw [i3 r hr hnd'.1, rr]; simp
      | succ k =>
        simp only [List.getElem_cons_succ]
        rw [i2 k (by simp at hk; omega), hm, r4]; exact congrArg _ (by omega)
    · intro q h1 h2
      simp at h2
      rw [i3 q h1 h2.2, rq q h1 h2.1]

/-! ## The wrapped function -/

/-- Reserved physical frame of a call with entry stack pointer `sp`: the six save
slots below `sp` and the return-address slot at `sp`. -/
def frame (sp : Nat) (p : Nat) : Prop := sp - 48 - X86.KBASE ≤ p ∧ p < sp + 8 - X86.KBASE

/-- Placement used inside the wrapper: base `base`, body `rsp = sp - 48`, the frame
holds what the prologue wrote. -/
def wEnv (base : Nat) (t0 : XSt) : Env :=
  ⟨base, t0.r RSP - 48, frame (t0.r RSP), (execL (pro base) t0).m.mem⟩

theorem fnCode_ok {C : List Instr} {base : Nat} {Fc : List XInstr} (h : fnCode C base = .ok Fc) :
    base < W ∧ ∃ P, lowerA C (epi ++ [.ret]) = .ok P ∧ Fc = pro base ++ P := by
  unfold fnCode at h
  by_cases hb : base ≥ W64
  · simp [hb, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  · simp only [hb, if_false, bind, Except.bind] at h
    cases hP : lowerA C (epi ++ [.ret]) with
    | error e => simp [hP] at h
    | ok P =>
      simp [hP, pure, Except.pure] at h
      exact ⟨by simp [W64] at hb; omega, P, rfl, h.symm⟩

theorem execL_append (A B : List XInstr) (t : XSt) : execL (A ++ B) t = execL B (execL A t) := by
  simp [execL, List.foldl_append]

/-- **SysV wrapper (G2).** Let `t0` be the machine at entry to the emitted function
(`rsp = sp` points at the return address, all in the direct map). Any safe Isa run
of `C` whose accesses avoid the call frame is matched by a run of the whole function
`pro ++ body ++ epi` to its `ret`, retiring exactly `7 + n + 6` instructions, after
which the callee-saved registers `rbx rbp r12 r13 r14 r15` and `rsp` hold their entry
values, the return address is intact, `DF` is unchanged, and Isa memory holds the
Isa result. Premise `hcpl : t0.m.cpl ≠ 3`: the function runs in supervisor mode, since
its stack and window are in the supervisor-only direct map. -/
theorem wrapper_result {C : List Instr} {base : Nat} {Fc : List XInstr}
    (hF : fnCode C base = .ok Fc) {t0 : XSt} (hsp : X86.KBASE + 48 ≤ t0.r RSP)
    (hcpl : t0.m.cpl ≠ 3)
    {s s' : MSt} {c : Cost Res} {n : Nat} (h : SRun C (wEnv base t0) 0 s C.length s' c n)
    (hreg : ∀ r q, homeO r = some q → t0.r q = s.regs r)
    (hword : ∀ r q, homeO r = some q → s.regs r < W)
    (hmem : ∀ a, Win (wEnv base t0) a → t0.m.mem (base + 8 * a - X86.KBASE) = s.mem a)
    (hmword : ∀ a, Win (wEnv base t0) a → s.mem a < W) :
    Steps C 0 s C.length s' c ∧
    ∃ t1, XSteps Fc 0 t0 (7 + start C C.length + 6) t1 (7 + n + 6) ∧
      fetchX Fc (7 + start C C.length + 6) = some .ret ∧
      (∀ q ∈ saved, t1.r q = t0.r q) ∧ t1.r RSP = t0.r RSP ∧
      t1.m.mem (t0.r RSP - X86.KBASE) = t0.m.mem (t0.r RSP - X86.KBASE) ∧ t1.df = t0.df ∧
      t1.r 0 = s'.regs 16 ∧
      (∀ a, Win (wEnv base t0) a → t1.m.mem (base + 8 * a - X86.KBASE) = s'.mem a) := by
  obtain ⟨hbase, P, hP, rfl⟩ := fnCode_ok hF
  generalize hsp' : t0.r RSP = sp at hsp
  -- prologue
  have hsv : ∀ r ∈ saved, r ≠ RSP := by decide
  obtain ⟨u1, u2, u3⟩ := pushes saved t0 hsv (by simp [saved]; omega) hcpl
  have hl6 : saved.length = 6 := rfl
  simp only [hl6, hsp'] at u1 u2 u3
  have hsp4 : t0.r 4 = sp := hsp'
  have htp : execL (pro base) t0 = (execL (saved.map .push) t0).set GP base := by
    simp only [pro, execL_append]; rfl
  have hR0 : Rel (wEnv base t0) s (execL (pro base) t0) := by
    rw [htp]
    refine ⟨?_, ?_, ?_, hword, ?_, hmword, fun _ _ => by simp only [wEnv]; rw [htp], ?_⟩
    · simp [wEnv]
    · simp [wEnv, GP, RSP, u1, hsp4]
    · intro r q hr
      obtain ⟨_, q4, _, _, q15⟩ := homeO_ne hr
      simp [q15, u1, q4, hreg r q hr]
    · intro a ha
      obtain ⟨k1, k2, k3⟩ := ha
      simp only [wEnv, frame, hsp'] at k1 k2 k3 ⊢
      simp only [set_mem]
      rw [u3 _ (by omega), hmem a ⟨k1, k2, by simp [wEnv, frame, hsp']; omega⟩]
    · simpa [XSt.set] using hcpl
  have hpl : (pro base).length = 7 := rfl
  have r0 : XSteps (pro base ++ P) 0 t0 7 (execL (pro base) t0) 7 := by
    have := run_seq (pro base ++ P) P (pro base) [] t0 (by simp)
      (by intro i hi; simp [pro, saved] at hi; rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)
    simpa [hpl] using this
  -- body
  obtain ⟨t1, r1, R1, -⟩ := sim hP h (execL (pro base) t0) (by omega) (by omega) hR0
  have r1' := r1.shift (pro base)
  simp only [hpl, Int.toNat_zero, start, List.take_zero, List.map_nil, List.sum_nil] at r1'
  -- epilogue
  obtain ⟨pre, hPe, hpre⟩ := sim_end hP
  have hlay : pro base ++ P = (pro base ++ pre) ++ epi ++ [.ret] := by simp [hPe]
  have r2 := run_seq (pro base ++ P) [.ret] epi (pro base ++ pre) t1 hlay (by decide)
  have e2 : ((pro base ++ pre).length : Int) = 7 + (start C C.length : Nat) := by
    simp [hpl, hpre]
  rw [e2] at r2
  have hepi : epi.length = 6 := rfl
  have r1rsp : t1.r RSP = sp - 48 := by rw [R1.rsp]; simp only [wEnv]; rw [hsp']
  obtain ⟨p1, p2, p3, p4⟩ := pops [15, 14, 13, 12, 5, 3] t1 (by decide) (by decide)
    (by rw [r1rsp]; omega) (R1.sup)
  have hfr : ∀ p, frame sp p → t1.m.mem p = (execL (saved.map .push) t0).m.mem p := by
    intro p hp; have := R1.frame p (by simp only [wEnv]; rw [hsp']; exact hp)
    rw [this]; show (execL (pro base) t0).m.mem p = _; rw [htp]; rfl
  refine ⟨h.toSteps, execL epi t1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := r0.trans (r1'.trans r2)
    rw [hepi] at this
    simpa [Int.add_assoc, Nat.add_assoc] using this
  · rw [hlay]; unfold fetchX
    rw [if_pos (by omega), show (7 + (start C C.length : Int) + 6).toNat =
      (pro base ++ pre ++ epi).length by simp [hpl, hpre, hepi]; omega]
    simp
  · intro q hq
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
    have small : i < 6 := hi
    have j : 5 - i < saved.reverse.length := by change 5 - i < 6; omega
    have rev : saved.reverse[5 - i]'j = saved[i]'hi := by
      rw [List.getElem_reverse]
      exact getElem_congr rfl (by change 6 - 1 - (5 - i) = i; omega) _
    have read : (execL epi t1).r (saved.reverse[5 - i]'j) =
        t1.m.mem (t1.r RSP + 8 * (5 - i) - X86.KBASE) := p2 (5 - i) j
    rw [rev, r1rsp, hfr _ (by unfold frame; omega)] at read
    refine read.trans ?_
    exact (congrArg (execL (saved.map .push) t0).m.mem (by omega :
      sp - 48 + 8 * (5 - i) - X86.KBASE = sp - 8 * (i + 1) - X86.KBASE)).trans (u2 i hi)
  · show (execL ([15, 14, 13, 12, 5, 3].map .pop) t1).r RSP = _
    rw [p1, r1rsp]; simp; omega
  · show (execL ([15, 14, 13, 12, 5, 3].map .pop) t1).m.mem _ = _
    rw [p4, hfr _ (by simp [frame]; omega), u3 _ (by omega)]
  · rw [execL_df, r1.df, htp]; simp [execL_df]
  · show (execL ([15, 14, 13, 12, 5, 3].map .pop) t1).r 0 = _
    rw [p3 0 (by decide) (by decide)]
    exact R1.reg 16 0 rfl
  · intro a ha
    show (execL ([15, 14, 13, 12, 5, 3].map .pop) t1).m.mem _ = _
    rw [p4]; exact R1.mem a ha

/-- Compatibility projection for callers that only observe memory. -/
theorem wrapper_correct {C : List Instr} {base : Nat} {Fc : List XInstr}
    (hF : fnCode C base = .ok Fc) {t0 : XSt} (hsp : X86.KBASE + 48 ≤ t0.r RSP)
    (hcpl : t0.m.cpl ≠ 3)
    {s s' : MSt} {c : Cost Res} {n : Nat} (h : SRun C (wEnv base t0) 0 s C.length s' c n)
    (hreg : ∀ r q, homeO r = some q → t0.r q = s.regs r)
    (hword : ∀ r q, homeO r = some q → s.regs r < W)
    (hmem : ∀ a, Win (wEnv base t0) a → t0.m.mem (base + 8 * a - X86.KBASE) = s.mem a)
    (hmword : ∀ a, Win (wEnv base t0) a → s.mem a < W) :
    Steps C 0 s C.length s' c ∧
    ∃ t1, XSteps Fc 0 t0 (7 + start C C.length + 6) t1 (7 + n + 6) ∧
      fetchX Fc (7 + start C C.length + 6) = some .ret ∧
      (∀ q ∈ saved, t1.r q = t0.r q) ∧ t1.r RSP = t0.r RSP ∧
      t1.m.mem (t0.r RSP - X86.KBASE) = t0.m.mem (t0.r RSP - X86.KBASE) ∧ t1.df = t0.df ∧
      (∀ a, Win (wEnv base t0) a → t1.m.mem (base + 8 * a - X86.KBASE) = s'.mem a) := by
  obtain ⟨steps, t, run, ret, savedRegs, sp, ra, df, _, mem⟩ :=
    wrapper_result hF hsp hcpl h hreg hword hmem hmword
  exact ⟨steps, t, run, ret, savedRegs, sp, ra, df, mem⟩

/-! ## Projection onto the SysV leaf boundary -/

open Hardware.SysVLeaf (Gpr) in
/-- SDM register numbers. -/
def gnum : Gpr → Nat
  | .rax => 0 | .rcx => 1 | .rdx => 2 | .rbx => 3 | .rsp => 4 | .rbp => 5 | .rsi => 6
  | .rdi => 7 | .r8 => 8 | .r9 => 9 | .r10 => 10 | .r11 => 11 | .r12 => 12 | .r13 => 13
  | .r14 => 14 | .r15 => 15

def proj (t : XSt) (rip : UInt64) : Hardware.SysVLeaf.State :=
  ⟨fun g => UInt64.ofNat (t.r (gnum g)), rip, t.df⟩

/-- **G2 at the SysV boundary.** Under `wrapper_correct`'s hypotheses (including
supervisor mode, `t0.m.cpl ≠ 3`) and the SysV
entry condition, executing the final `ret` (which pops the intact return address)
yields `SysVLeaf.returned`: callee-saved registers equal, `rsp` back to entry `+ 8`,
`rip` = return address, `DF` clear. -/
theorem wrapper_sysv {C : List Instr} {base : Nat} {Fc : List XInstr}
    (hF : fnCode C base = .ok Fc) {t0 : XSt} (hsp : X86.KBASE + 48 ≤ t0.r RSP)
    (hcpl : t0.m.cpl ≠ 3)
    {s s' : MSt} {c : Cost Res} {n : Nat} (h : SRun C (wEnv base t0) 0 s C.length s' c n)
    (hreg : ∀ r q, homeO r = some q → t0.r q = s.regs r)
    (hword : ∀ r q, homeO r = some q → s.regs r < W)
    (hmem : ∀ a, Win (wEnv base t0) a → t0.m.mem (base + 8 * a - X86.KBASE) = s.mem a)
    (hmword : ∀ a, Win (wEnv base t0) a → s.mem a < W)
    (rip0 : UInt64) (he : Hardware.SysVLeaf.entry (proj t0 rip0)) :
    let ra := UInt64.ofNat (t0.m.mem (t0.r RSP - X86.KBASE))
    ∃ t1, XSteps Fc 0 t0 (7 + start C C.length + 6) t1 (7 + n + 6) ∧
      fetchX Fc (7 + start C C.length + 6) = some .ret ∧
      UInt64.ofNat (t1.m.mem (t1.r RSP - X86.KBASE)) = ra ∧
      Hardware.SysVLeaf.returned (proj t0 rip0) (proj (exec1 .ret t1) ra) ra ∧
      (∀ a, Win (wEnv base t0) a → (exec1 .ret t1).m.mem (base + 8 * a - X86.KBASE) = s'.mem a) := by
  intro ra
  obtain ⟨-, t1, r, hf, hsv, hrsp, hra, hdf, hm⟩ := wrapper_correct hF hsp hcpl h hreg hword hmem hmword
  refine ⟨t1, r, hf, by rw [hrsp, hra], ⟨?_, ?_, rfl, ?_⟩, ?_⟩
  · intro g hg
    simp only [Hardware.SysVLeaf.saved, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [proj, gnum, exec1, RSP, hsv 3 (by decide), hsv 5 (by decide), hsv 12 (by decide),
        hsv 13 (by decide), hsv 14 (by decide), hsv 15 (by decide)]
  · have h4 : t1.r 4 = t0.r 4 := hrsp
    simp [proj, gnum, exec1, RSP, h4]
  · simp [proj, exec1, hdf]; exact he.2
  · intro a ha; simp [exec1]; exact hm a ha

end FormLang.Backend.X64
