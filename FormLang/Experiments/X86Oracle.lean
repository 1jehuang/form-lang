import Std

/-!
# Experiment (G13): environment-oracle instructions

`rdrand`, `rdseed`, `rdtscp`, `cpuid` and `xgetbv` return values chosen by the
machine, not computed from program state. A `World` fixes those choices for one
run on one logical processor. Programs are proved correct for every `World`
satisfying `Valid`, and `Valid` only records restrictions the Intel SDM states
(vol. 2 instruction pages, vol. 1 §13.3, vol. 3 §17.17):

* RDRAND/RDSEED: CF=1 with a value, or CF=0 with the destination zeroed. No
  success rate is assumed, so `no_retry_bound`: for every retry budget some
  valid world fails every attempt. Callers must handle failure.
* RDTSCP: returns IA32_TSC_AUX unchanged; TSC is monotone only under the
  invariant-TSC precondition CPUID.80000007H:EDX[8]. Without it,
  `tsc_may_decrease`.
* CPUID: CPUID.1:ECX[27] (OSXSAVE) mirrors CR4.OSXSAVE. Results are fixed per
  world (one logical processor, CR4 unchanged) but differ between worlds, so
  `cpuid_not_constant`: they cannot be folded at compile time.
* XGETBV: #UD unless CR4.OSXSAVE. XCR0[0] = 1. Only ECX = 0 is modelled;
  other ECX values are `unspecified`, not given a guessed meaning.

Not imported by production modules. Build with
`lake env lean FormLang/Experiments/X86Oracle.lean`.
-/

namespace FormLang.Experiments.X86Oracle

structure World where
  rand : Nat → Option Nat      -- outcome of the n-th RDRAND attempt
  seed : Nat → Option Nat      -- outcome of the n-th RDSEED attempt
  tsc : Nat → Nat              -- TSC observed by the n-th RDTSCP
  tscAux : Nat
  cpuid : Nat → Nat → Nat × Nat × Nat × Nat   -- (leaf, subleaf) ↦ (eax, ebx, ecx, edx)
  osxsave : Bool               -- CR4.OSXSAVE
  xcr0 : Nat

def invariantTsc (w : World) : Prop := ((w.cpuid 0x80000007 0).2.2.2).testBit 8 = true

/-- The SDM-stated restrictions. Everything else is left open. -/
structure Valid (w : World) : Prop where
  rand64 : ∀ n v, w.rand n = some v → v < 2 ^ 64
  seed64 : ∀ n v, w.seed n = some v → v < 2 ^ 64
  osxsave_bit : ((w.cpuid 1 0).2.2.1).testBit 27 = w.osxsave
  xcr0_x87 : w.xcr0.testBit 0 = true
  tsc_mono : invariantTsc w → ∀ i j, i ≤ j → w.tsc i ≤ w.tsc j

structure Ctr where
  rand : Nat := 0
  seed : Nat := 0
  tsc : Nat := 0

inductive Instr
  | rdrand | rdseed | rdtscp
  | cpuid (leaf sub : Nat)
  | xgetbv (ecx : Nat)

inductive Result
  | carry (cf : Bool) (v : Nat)
  | tscp (t aux : Nat)
  | regs (eax ebx ecx edx : Nat)
  | val (v : Nat)
  | ud                      -- #UD
  | unspecified             -- outside the modelled fragment
  deriving DecidableEq, Repr

def exec (w : World) (c : Ctr) : Instr → Result × Ctr
  | .rdrand => (match w.rand c.rand with
      | some v => .carry true v
      | none => .carry false 0, {c with rand := c.rand + 1})
  | .rdseed => (match w.seed c.seed with
      | some v => .carry true v
      | none => .carry false 0, {c with seed := c.seed + 1})
  | .rdtscp => (.tscp (w.tsc c.tsc) w.tscAux, {c with tsc := c.tsc + 1})
  | .cpuid l s => let (a, b, d, e) := w.cpuid l s; (.regs a b d e, c)
  | .xgetbv e => (if !w.osxsave then .ud else if e = 0 then .val w.xcr0 else .unspecified, c)

/-! ## RDRAND with bounded retry -/

theorem rdrand_fail_zero (w : World) (c : Ctr) (cf v) :
    (exec w c .rdrand).1 = .carry cf v → cf = false → v = 0 := by
  simp only [exec]; cases w.rand c.rand <;> simp_all

/-- Try RDRAND at most `n` times. -/
def retry (w : World) : Nat → Ctr → Option Nat × Ctr
  | 0, c => (none, c)
  | n + 1, c => match exec w c .rdrand with
    | (.carry true v, c') => (some v, c')
    | (_, c') => retry w n c'

theorem retry_ctr (w : World) (n : Nat) (c : Ctr) :
    ∃ k ≤ n, (retry w n c).2 = {c with rand := c.rand + k} := by
  induction n generalizing c with
  | zero => exact ⟨0, Nat.le_refl _, rfl⟩
  | succ n ih =>
    simp only [retry, exec]
    cases h : w.rand c.rand with
    | some v => exact ⟨1, by omega, rfl⟩
    | none =>
      obtain ⟨k, hk, e⟩ := ih {c with rand := c.rand + 1}
      exact ⟨k + 1, by omega, by simp only at e ⊢; rw [e]; simp [Nat.add_assoc, Nat.add_comm 1]⟩

/-- A returned value came from a successful attempt within the budget, after
only failed attempts. -/
theorem retry_some (w : World) (n : Nat) (c : Ctr) (v : Nat) (h : (retry w n c).1 = some v) :
    ∃ i < n, w.rand (c.rand + i) = some v ∧ ∀ j < i, w.rand (c.rand + j) = none := by
  induction n generalizing c with
  | zero => simp [retry] at h
  | succ n ih =>
    simp only [retry, exec] at h
    cases hr : w.rand c.rand with
    | some u => simp [hr] at h; exact ⟨0, by omega, by simp [hr, h], by simp⟩
    | none =>
      simp [hr] at h
      obtain ⟨i, hi, hv, hb⟩ := ih _ h
      refine ⟨i + 1, by omega, by simpa [Nat.add_assoc, Nat.add_comm 1] using hv, ?_⟩
      intro j hj
      cases j with
      | zero => simpa using hr
      | succ j => simpa [Nat.add_assoc, Nat.add_comm 1] using hb j (by omega)

/-- Failure means every attempt in the budget failed. -/
theorem retry_none (w : World) (n : Nat) (c : Ctr) (h : (retry w n c).1 = none) :
    ∀ i < n, w.rand (c.rand + i) = none := by
  induction n generalizing c with
  | zero => intro i hi; omega
  | succ n ih =>
    simp only [retry, exec] at h
    cases hr : w.rand c.rand with
    | some u => simp [hr] at h
    | none =>
      simp [hr] at h
      intro i hi
      cases i with
      | zero => simpa using hr
      | succ i => simpa [Nat.add_assoc, Nat.add_comm 1] using ih _ h i (by omega)

/-- A world in which every oracle query fails or returns zero. -/
def stingy : World :=
  ⟨fun _ => none, fun _ => none, fun _ => 0, 0, fun _ _ => (0, 0, 0, 0), false, 1⟩

theorem stingy_valid : Valid stingy :=
  ⟨by simp [stingy], by simp [stingy], by decide, by decide, fun _ _ _ _ => Nat.le_refl _⟩

/-- **No retry budget is enough.** The SDM promises no success rate. -/
theorem no_retry_bound (n : Nat) (c : Ctr) : ∃ w, Valid w ∧ (retry w n c).1 = none := by
  refine ⟨stingy, stingy_valid, ?_⟩
  cases h : (retry stingy n c).1 with
  | none => rfl
  | some v => obtain ⟨i, -, hv, -⟩ := retry_some _ _ _ _ h; simp [stingy] at hv

/-! ## RDTSCP -/

/-- Two successive RDTSCP: `aux` is IA32_TSC_AUX both times, and with
invariant TSC the second reading is not smaller. -/
theorem rdtscp_pair (w : World) (hv : Valid w) (c : Ctr) :
    let (r1, c1) := exec w c .rdtscp
    let (r2, _) := exec w c1 .rdtscp
    ∃ t1 t2, r1 = .tscp t1 w.tscAux ∧ r2 = .tscp t2 w.tscAux ∧ (invariantTsc w → t1 ≤ t2) :=
  ⟨_, _, rfl, rfl, fun hi => hv.tsc_mono hi _ _ (by simp)⟩

def backwards : World := {stingy with tsc := fun n => if n = 0 then 5 else 3}

theorem tsc_may_decrease : Valid backwards ∧ ¬ invariantTsc backwards ∧
    (exec backwards {} .rdtscp).1 = .tscp 5 0 ∧
    (exec backwards (exec backwards {} .rdtscp).2 .rdtscp).1 = .tscp 3 0 :=
  ⟨⟨by simp [backwards, stingy], by simp [backwards, stingy], by decide, by decide,
    fun h => absurd h (by simp [invariantTsc, backwards, stingy])⟩,
    by simp [invariantTsc, backwards, stingy], rfl, rfl⟩

/-! ## CPUID and XGETBV -/

/-- CPUID does not consume oracle state: repeated queries agree in one world. -/
theorem cpuid_stable (w : World) (c c' : Ctr) (l s : Nat) :
    (exec w c (.cpuid l s)).1 = (exec w c' (.cpuid l s)).1 := rfl

theorem cpuid_not_constant : ∃ w₁ w₂, Valid w₁ ∧ Valid w₂ ∧
    (exec w₁ {} (.cpuid 1 0)).1 ≠ (exec w₂ {} (.cpuid 1 0)).1 := by
  refine ⟨stingy, {stingy with cpuid := fun _ _ => (0, 0, 2 ^ 27, 0), osxsave := true},
    stingy_valid, ⟨by simp [stingy], by simp [stingy], by decide, by decide, fun _ _ _ _ => Nat.le_refl _⟩,
    by decide⟩

/-- XCR0 read guarded by the CPUID OSXSAVE bit, as `hwcap` does it. -/
def readXcr0 (w : World) (c : Ctr) : Option Nat :=
  match exec w c (.cpuid 1 0) with
  | (.regs _ _ ecx _, c') =>
    if ecx.testBit 27 then match (exec w c' (.xgetbv 0)).1 with
      | .val v => some v
      | _ => none
    else none
  | _ => none

/-- **Every valid world:** the guarded read never faults, returns XCR0 exactly
when XSAVE is OS-enabled, and the returned XCR0 has the x87 bit set. -/
theorem readXcr0_spec (w : World) (hv : Valid w) (c : Ctr) :
    readXcr0 w c = (if w.osxsave then some w.xcr0 else none) ∧
    ∀ v, readXcr0 w c = some v → v.testBit 0 = true := by
  have key : readXcr0 w c = if w.osxsave then some w.xcr0 else none := by
    have hb := hv.osxsave_bit
    unfold readXcr0 exec
    cases ho : w.osxsave <;> simp_all
  refine ⟨key, fun v h => ?_⟩
  rw [key] at h
  have := hv.xcr0_x87
  split at h <;> simp at h; exact h ▸ this

theorem xgetbv_ud_without_osxsave (w : World) (c : Ctr) (h : w.osxsave = false) (e : Nat) :
    (exec w c (.xgetbv e)).1 = .ud := by simp [exec, h]

end FormLang.Experiments.X86Oracle
