import FormLang.Backend.X64Proof
import FormLang.Failure

/-!
# `copy_from_user` through the x86-64 backend, with its fixup table (G6)

`X64.ucCode` is the leaf emitted as `form_copy_from_user.o`; `X64.ucTable` is its
`__ex_table`. This file gives `XInstr` a **faulting** semantics for user loads and
proves the fixup contract end to end:

* `FSteps`: `XSteps` plus user loads. A `mov rd, [ra]` with `ra < KBASE` (the user half)
  reads the user view `user va`; if that is `none` (a #PF: unmapped, not present, no
  permission), execution resumes at the fixup landing of the faulting `pc` with the state
  at the fault, and with no entry it is stuck (`unhandled_stuck`). Kernel-half accesses
  are `X86.step` as in `X64Proof`.
* `uc_x64`: the x86 run of `ucCode` **refines** the abstract `Fixup.UserCopy` program of
  `Failure.lean`: `rax` is its `rem` and the destination quadwords are its `dst`, on the
  user view `fun i => user (src + 8 i)`.
* `uc_x64_contract`: hence the `copy_from_user` contract on the machine: `rax = n - j`,
  quadwords before `j` copied from user memory, the one at `src + 8 j` faulted if `j < n`,
  no other physical word changed, callee-saved registers, `rsp` and `DF` preserved.
* `uc_obj_table`: the `.o` table entry is the byte image of `ucTable`: faulting
  instruction at `.text+0x1d` (`48 8b 06`, `mov rax, [rsi]`), landing at `.text+0x33`.

Trusted, as for G1/G2: the byte encoders and the ELF writer (checked by
`scripts/x64-obj.sh`: readelf/objdump, a SIGSEGV-driven differential test and two killed
mutants). Model scope: user faults are decided by a frozen user view (`Hardware.UserCopy`
binds such a view to the x86 page walk for bytes); no concurrent remapping, the user
range is assumed already `access_ok` (`src + 8 n ≤ KBASE`).
-/

set_option linter.deprecated false

namespace FormLang.Backend.X64

/-- Fixup table as `Failure.Fixup.Table` (instruction indices). -/
def tblOf (T : List Fixup) : FormLang.Fixup.Table := T.map fun e => (e.insn, e.land)

/-- `i` is a user-half load in state `t`. -/
def UserLd (i : XInstr) (t : XSt) : Prop := ∃ rd ra, i = .ld rd ra ∧ t.r ra < X86.KBASE

/-- Execution with user faults and a fixup table. The `Nat` counts retired
instructions (a faulting load does not retire). -/
inductive FSteps (P : List XInstr) (T : List Fixup) (user : Nat → Option Nat) :
    Int → XSt → Int → XSt → Nat → Prop where
  | refl {pc t} : FSteps P T user pc t pc t 0
  | step {pc t i pc' pc'' t'' n} : fetchX P pc = some i → ¬ UserLd i t → next i pc t = some pc' →
      FSteps P T user pc' (exec1 i t) pc'' t'' n → FSteps P T user pc t pc'' t'' (n + 1)
  | uld {pc t rd ra v pc'' t'' n} : fetchX P pc = some (.ld rd ra) → t.r ra < X86.KBASE →
      user (t.r ra) = some v → FSteps P T user (pc + 1) (t.set rd v) pc'' t'' n →
      FSteps P T user pc t pc'' t'' (n + 1)
  | fault {pc t rd ra l pc'' t'' n} : fetchX P pc = some (.ld rd ra) → t.r ra < X86.KBASE →
      user (t.r ra) = none → FormLang.Fixup.lookup (tblOf T) pc.toNat = some l →
      FSteps P T user l t pc'' t'' n → FSteps P T user pc t pc'' t'' n

/-- **The table is necessary.** A faulting user load with no entry makes no progress:
every run from it is empty (the machine-level `unhandled` outcome). -/
theorem unhandled_stuck {P : List XInstr} {T : List Fixup} {user : Nat → Option Nat}
    {pc pc' : Int} {t t' : XSt} {rd ra n : Nat} (hf : fetchX P pc = some (.ld rd ra))
    (hk : t.r ra < X86.KBASE) (hu : user (t.r ra) = none)
    (hl : FormLang.Fixup.lookup (tblOf T) pc.toNat = none) (h : FSteps P T user pc t pc' t' n) :
    pc' = pc ∧ t' = t ∧ n = 0 := by
  cases h with
  | refl => exact ⟨rfl, rfl, rfl⟩
  | step hf' hn _ _ => rw [hf] at hf'; cases hf'; exact absurd ⟨rd, ra, rfl, hk⟩ hn
  | uld hf' _ hv _ => rw [hf] at hf'; cases hf'; rw [hu] at hv; cases hv
  | fault _ _ _ hl' _ => rw [hl] at hl'; cases hl'

/-! ## The leaf -/

/-- Every load in `ucCode` has a fixup entry, landing on the return path. -/
theorem uc_covers (pc rd ra : Nat) (h : ucCode[pc]? = some (.ld rd ra)) :
    FormLang.Fixup.lookup (tblOf ucTable) pc = some 10 := by
  rcases pc with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | pc <;> simp [ucCode] at h
  rfl

/-- The emitted table, in bytes: one read entry, `.text+0x1d` ↦ `.text+0x33`. -/
theorem uc_obj_table : exBytes ucCode ucTable = .ok [(0x1d, 0x33, false)] := rfl

/-- The faulting instruction's bytes are `mov rax, [rsi]`, the landing `mov rax, rdx`. -/
theorem uc_obj_bytes : ucCode[4]? = some (.ld 0 6) ∧ bytePos ucCode 4 = 0x1d ∧
    enc 0 (.ld 0 6) = .ok [0x48, 0x8b, 0x06] ∧
    ucCode[10]? = some (.movR 0 2) ∧ bytePos ucCode 10 = 0x33 ∧
    enc 0 (.movR 0 2) = .ok [0x48, 0x89, 0xd0] := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Without the entry (the `_mut_notable` mutant) the first faulting copy is stuck. -/
example (user : Nat → Option Nat) (t t' : XSt) (pc' : Int) (n : Nat)
    (hk : t.r 6 < X86.KBASE) (hu : user (t.r 6) = none) (h : FSteps ucCode [] user 4 t pc' t' n) :
    pc' = 4 := (unhandled_stuck (rd := 0) rfl hk hu rfl h).1

theorem fstep_seq {P : List XInstr} {T : List Fixup} {user : Nat → Option Nat} {pc pc'' : Int}
    {t t'' : XSt} {i : XInstr} {n : Nat} (hf : fetchX P pc = some i) (hu : ¬ UserLd i t)
    (hs : isSeq i = true) (h : FSteps P T user (pc + 1) (exec1 i t) pc'' t'' n) :
    FSteps P T user pc t pc'' t'' (n + 1) := .step hf hu (next_seq hs pc t) h

@[simp] theorem r_mk (m : X86.MSt) (c z f : Bool) (q : Nat) : (XSt.mk m c z f).r q = m.reg q := rfl
@[simp] theorem reg_r (t : XSt) (q : Nat) : t.m.reg q = t.r q := rfl

/-- User view in quadwords, destination quadwords (physical, direct map). -/
def uw (user : Nat → Option Nat) (s : Nat) (i : Nat) : Option Nat := user (s + 8 * i)
def dw (D : Nat) (t : XSt) (i : Nat) : Nat := t.m.mem (D + 8 * i)

open FormLang.Fixup.UserCopy in
/-- Loop invariant at `pc 2`, `i` quadwords done: the run reaches `ret` (pc 11) with
`rax` = quadwords not copied and the destination as in `Failure`'s `spec`. Requires
supervisor mode (`t.m.cpl ≠ 3`): the destination is in the supervisor-only direct map. -/
theorem uc_loop (user : Nat → Option Nat) (s d n : Nat) (hd : X86.KBASE ≤ d)
    (hdw : d + 8 * n < W) (hs : s + 8 * n ≤ X86.KBASE) :
    ∀ k (t : XSt) i, n - i = k → i ≤ n → t.r 6 = s + 8 * i → t.r 7 = d + 8 * i →
      t.r 2 = n - i → t.r 8 = 8 → t.r 9 = 1 → t.m.cpl ≠ 3 →
      ∃ t' c, FSteps ucCode ucTable user 2 t 11 t' c ∧
        t'.r 0 = n - (spec (uw user s) 0 0 n (dw (d - X86.KBASE) t) i).2 ∧
        (∀ a, dw (d - X86.KBASE) t' a = (spec (uw user s) 0 0 n (dw (d - X86.KBASE) t) i).1 a) ∧
        (∀ p, (∀ a, p ≠ d - X86.KBASE + 8 * a) → t'.m.mem p = t.m.mem p) ∧
        (∀ q, q ≠ 0 → q ≠ 2 → q ≠ 6 → q ≠ 7 → t'.r q = t.r q) ∧ t'.df = t.df := by
  intro k
  induction k with
  | zero =>
    intro t i hk hi h6 h7 h2 h8 h9 _
    have e : i = n := by omega
    subst e
    have hz : (exec1 (.test 2) t).zf = true := by simp [exec1, h2]
    have hsp : spec (uw user s) 0 0 i (dw (d - X86.KBASE) t) i = (dw (d - X86.KBASE) t, i) := by
      rw [spec]; simp
    refine ⟨exec1 (.movR 0 2) (exec1 (.jz 7) (exec1 (.test 2) t)), 3, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact fstep_seq (i := .test 2) rfl (by simp [UserLd]) rfl <|
        .step (i := .jz 7) (pc' := 10) rfl (by simp [UserLd]) (by simp [next, hz]) <|
        fstep_seq (i := .movR 0 2) rfl (by simp [UserLd]) rfl .refl
    · rw [hsp]; simp [exec1, h2]
    · intro a; rw [hsp]; simp [exec1, dw]
    · intro p _; simp [exec1]
    · intro q h0 _ _ _; simp [exec1, h0]
    · simp [exec1]
  | succ k ih =>
    intro t i hk hi h6 h7 h2 h8 h9 hcpl
    have hlt : i < n := by omega
    have hz : (exec1 (.test 2) t).zf = false := by simp [exec1, h2]; omega
    have hk6 : (exec1 (.jz 7) (exec1 (.test 2) t)).r 6 < X86.KBASE := by simp [exec1, h6]; omega
    have hu6 : (exec1 (.jz 7) (exec1 (.test 2) t)).r 6 = s + 8 * i := by simp [exec1, h6]
    have j1 : next (.jz 7) 3 (exec1 (.test 2) t) = some 4 := by simp [next, hz]
    cases hu : user (s + 8 * i) with
    | none =>
      have hsp : spec (uw user s) 0 0 n (dw (d - X86.KBASE) t) i = (dw (d - X86.KBASE) t, i) := by
        rw [spec]; simp [hlt, uw, hu]
      have hm : FSteps ucCode ucTable user ((10 : Nat) : Int) (exec1 (.jz 7) (exec1 (.test 2) t)) 11
          (exec1 (.movR 0 2) (exec1 (.jz 7) (exec1 (.test 2) t))) 1 :=
        fstep_seq (pc := 10) (i := .movR 0 2) rfl (by simp [UserLd]) rfl .refl
      refine ⟨exec1 (.movR 0 2) (exec1 (.jz 7) (exec1 (.test 2) t)), 3, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact fstep_seq (i := .test 2) rfl (by simp [UserLd]) rfl <|
          .step (i := .jz 7) rfl (by simp [UserLd]) j1 <|
          .fault (rd := 0) (ra := 6) (l := 10) rfl hk6 (by rw [hu6]; exact hu) rfl hm
      · rw [hsp]; simp [exec1, h2]
      · intro a; rw [hsp]; simp [exec1, dw]
      · intro p _; simp [exec1]
      · intro q h0 _ _ _; simp [exec1, h0]
      · simp [exec1]
    | some v =>
      obtain ⟨T2, hT2⟩ : ∃ T2, T2 = (exec1 (.jz 7) (exec1 (.test 2) t)).set 0 v := ⟨_, rfl⟩
      have hT2r : ∀ q, T2.r q = if q = 0 then v else t.r q := by intro q; subst hT2; simp [exec1]
      have hT2m : T2.m.mem = t.m.mem := by subst hT2; simp [exec1]
      have hT2d : T2.df = t.df := by subst hT2; simp [exec1]
      have hD : d + 8 * i - X86.KBASE = d - X86.KBASE + 8 * i := by omega
      have e3 : exec1 (.st 7 0) T2 = T2.setM (d - X86.KBASE + 8 * i) v := by
        simp only [exec1]; rw [x86_st (by rw [hT2r]; simp [h7]; omega) (by subst hT2; simpa [exec1] using hcpl), hT2r 7, hT2r 0]; simp [h7, hD]
      obtain ⟨t6, ht6⟩ : ∃ t6, t6 = exec1 (.subR 2 9) (exec1 (.lea 7 7 8) (exec1 (.lea 6 6 8)
          (T2.setM (d - X86.KBASE + 8 * i) v))) := ⟨_, rfl⟩
      have r6 : ∀ q, t6.r q = if q = 2 then n - (i + 1) else if q = 7 then d + 8 * (i + 1)
          else if q = 6 then s + 8 * (i + 1) else if q = 0 then v else t.r q := by
        intro q; subst ht6
        simp only [exec1, x86_add, set_r, setM_r, hT2r]
        by_cases q2 : q = 2
        · subst q2; simp [h2, h9]
          rw [show ((n - i : Nat) : Int) - 1 = ((n - (i + 1) : Nat) : Int) by omega, wr_nat (by omega)]
        · by_cases q7 : q = 7
          · subst q7; simp [h7, h8]; omega
          · by_cases q6 : q = 6
            · subst q6; simp [h6, h8]; omega
            · simp [q2, q7, q6, hT2r]
      have m6 : t6.m.mem = X86.upd t.m.mem (d - X86.KBASE + 8 * i) v := by
        subst ht6; simp [exec1, x86_add, hT2m]
      have df6 : t6.df = t.df := by subst ht6; simp [exec1, x86_add, hT2d]
      obtain ⟨t', c, hr, h0, hw, hm, hq, hdf⟩ := ih t6 (i + 1) (by omega) (by omega)
        (by rw [r6]; simp) (by rw [r6]; simp)
        (by rw [r6]; simp) (by rw [r6]; simp [h8]) (by rw [r6]; simp [h9])
        (by subst ht6 hT2; simpa [exec1, x86_add] using hcpl)
      have hdw6 : dw (d - X86.KBASE) t6 = fun x => if x = 0 + i then v else dw (d - X86.KBASE) t x := by
        funext x; simp only [dw, m6, X86.upd]
        by_cases hx : x = i
        · simp [hx]
        · have : ¬ (8 * x = 8 * i) := by omega
          simp [hx, this]
      have hsp : spec (uw user s) 0 0 n (dw (d - X86.KBASE) t) i =
          spec (uw user s) 0 0 n (dw (d - X86.KBASE) t6) (i + 1) := by
        rw [spec_some (v := v) hlt (by simpa [uw] using hu), hdw6]
      refine ⟨t', c + 8, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · refine fstep_seq (i := .test 2) rfl (by simp [UserLd]) rfl <|
          .step (i := .jz 7) rfl (by simp [UserLd]) j1 <|
          .uld (rd := 0) (ra := 6) (v := v) rfl hk6 (by rw [hu6]; exact hu) ?_
        rw [← hT2]
        refine fstep_seq (i := .st 7 0) rfl (by rintro ⟨_, _, h, _⟩; cases h) rfl ?_
        rw [e3]
        refine fstep_seq (i := .lea 6 6 8) rfl (by simp [UserLd]) rfl <|
          fstep_seq (i := .lea 7 7 8) rfl (by simp [UserLd]) rfl <|
          fstep_seq (i := .subR 2 9) rfl (by simp [UserLd]) rfl ?_
        rw [← ht6]
        exact .step (i := .jmp (-7)) rfl (by simp [UserLd]) rfl hr
      · rw [h0, hsp]
      · intro a; rw [hw, hsp]
      · intro p hp
        rw [hm p hp, m6]; simp only [X86.upd]; rw [if_neg (hp i)]
      · intro q a b c' e
        rw [hq q a b c' e, r6]; simp [a, b, c', e]
      · rw [hdf, df6]

open FormLang.Fixup FormLang.Fixup.UserCopy in
/-- **Refinement.** Called with `rdi = d` (kernel buffer, direct map), `rsi = s` (user,
`access_ok`), `rdx = n`, `ucCode` reaches its `ret` and agrees with the abstract
`copy_from_user` of `Failure.lean` run on the quadword user view: `rax` is `rem`, the
destination quadwords are `dst`; no other physical word, no callee-saved register, `rsp`
or `DF` changes. Premise `hc : t.m.cpl ≠ 3`: kernel code, supervisor-only direct map. -/
theorem uc_x64 (user : Nat → Option Nat) (t : XSt) (s d n : Nat) (hd : X86.KBASE ≤ d)
    (hdw : d + 8 * n < W) (hs : s + 8 * n ≤ X86.KBASE)
    (h6 : t.r 6 = s) (h7 : t.r 7 = d) (h2 : t.r 2 = n) (hc : t.m.cpl ≠ 3) :
    ∃ t' c s', FSteps ucCode ucTable user 0 t 11 t' c ∧
      run sem (prog 0 0 n) table (4 * n + 3) 0 ⟨uw user s, dw (d - X86.KBASE) t, 0, 0, 0⟩ = .ok s' ∧
      t'.r 0 = s'.rem ∧ (∀ a, dw (d - X86.KBASE) t' a = s'.dst a) ∧
      (∀ p, (∀ a, p ≠ d - X86.KBASE + 8 * a) → t'.m.mem p = t.m.mem p) ∧
      (∀ q ∈ [3, RSP, 5, 12, 13, 14, 15], t'.r q = t.r q) ∧ t'.df = t.df := by
  let t0 := (t.set 8 8).set 9 1
  obtain ⟨t', c, hr, h0, hw, hm, hq, hdf⟩ := uc_loop user s d n hd hdw hs (n - 0) t0 0 rfl
    (by omega) (by simp [t0, h6]) (by simp [t0, h7]) (by simp [t0, h2]) (by simp [t0])
    (by simp [t0]) (by simpa [t0, XSt.set] using hc)
  obtain ⟨s', hrun, _, hd', hrem⟩ := uc_run 0 0 n (n - 0) ⟨uw user s, dw (d - X86.KBASE) t, 0, 0, 0⟩
    rfl (by simp) (4 * n + 3) (by omega)
  have ht0 : dw (d - X86.KBASE) t0 = dw (d - X86.KBASE) t := rfl
  refine ⟨t', c + 2, s', ?_, hrun, ?_, ?_, ?_, ?_, ?_⟩
  · exact fstep_seq (i := .movI 8 8) rfl (by simp [UserLd]) rfl <|
      fstep_seq (i := .movI 9 1) rfl (by simp [UserLd]) rfl hr
  · rw [h0, hrem, ht0]
  · intro a; rw [hw, hd', ht0]
  · exact hm
  · intro q hq'
    have hq'' : q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 12 ∨ q = 13 ∨ q = 14 ∨ q = 15 := by
      simpa [RSP] using hq'
    rw [hq q (by omega) (by omega) (by omega) (by omega)]
    have h8 : q ≠ 8 := by omega
    have h9 : q ≠ 9 := by omega
    simp [t0, h8, h9]
  · rw [hdf]; rfl

open FormLang.Fixup.UserCopy in
/-- **Machine `copy_from_user` contract** (via `uc_contract`): `rax = n - j`; the first `j`
user quadwords were readable and copied; if `j < n` the one at `s + 8 j` faulted (and was
recovered through the table entry, never an unhandled fault); nothing else changed.
Premise `hcpl : t.m.cpl ≠ 3`: kernel code, supervisor-only direct map. -/
theorem uc_x64_contract (user : Nat → Option Nat) (t : XSt) (s d n : Nat) (hd : X86.KBASE ≤ d)
    (hdw : d + 8 * n < W) (hs : s + 8 * n ≤ X86.KBASE)
    (h6 : t.r 6 = s) (h7 : t.r 7 = d) (h2 : t.r 2 = n) (hcpl : t.m.cpl ≠ 3) :
    ∃ t' c j, FSteps ucCode ucTable user 0 t 11 t' c ∧ t'.r 0 = n - j ∧ j ≤ n ∧
      (∀ m < j, user (s + 8 * m) = some (t'.m.mem (d - X86.KBASE + 8 * m))) ∧
      (j < n → user (s + 8 * j) = none) ∧
      (∀ p, (∀ m < j, p ≠ d - X86.KBASE + 8 * m) → t'.m.mem p = t.m.mem p) ∧
      (∀ q ∈ [3, RSP, 5, 12, 13, 14, 15], t'.r q = t.r q) ∧ t'.df = t.df := by
  obtain ⟨t', c, s', hr, hrun, h0, hw, hm, hq, hdf⟩ := uc_x64 user t s d n hd hdw hs h6 h7 h2 hcpl
  obtain ⟨s'', j, hrun', hrem, hj, hc, hf, hu⟩ :=
    uc_contract 0 0 n ⟨uw user s, dw (d - X86.KBASE) t, 0, 0, 0⟩ rfl
  rw [hrun] at hrun'; cases hrun'
  refine ⟨t', c, j, hr, by rw [h0, hrem], hj, ?_, ?_, ?_, hq, hdf⟩
  · intro m hm'; have := hc m hm'; simp [uw] at this; rw [this, ← hw]; rfl
  · intro h; simpa [uw] using hf h
  · intro p hp
    by_cases hw' : ∃ a, p = d - X86.KBASE + 8 * a
    · obtain ⟨a, rfl⟩ := hw'
      have := hw a; simp only [dw] at this; rw [this, hu a (fun m hm' e => hp m hm' (by simp [e]))]
      rfl
    · exact hm p (fun a e => hw' ⟨a, e⟩)

end FormLang.Backend.X64
