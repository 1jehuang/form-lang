import FormLang.Sys.Core

/-!
`r0`, `r1`, `r3`, `r4` index four distinct words (start, remaining,
address out, success out). The stored start is a byte address. Remaining
and `r2` are byte counts. No payload is accessed. Zero always fits, even
in an empty region. For x64 supply accessible words at `gp + 8 * index`
and satisfy `Fits64` below. Overflow is a caller precondition, not a
second failure mode.
-/
namespace FormLang.Sys.KCarve
open Isa Sys

/-- Saturating subtraction yields zero exactly when the request fits.
Only r16 (remaining), r17 (excess then flag), r18 (cursor) are scratch. -/
def carve : Sys Unit := do
  let left ← load (arg 1)
  let flag ← sub (arg 2) left
  ifZero flag (do
    let p ← load (arg 0)
    store (arg 3) p
    setAdd p p (arg 2)
    store (arg 0) p
    setSub left left (arg 2)
    store (arg 1) left
    setImm flag 1
    store (arg 4) flag) (do
    setImm flag 0
    store (arg 4) flag)

abbrev start (s : MSt) := s.mem (s.regs 0)
abbrev remaining (s : MSt) := s.mem (s.regs 1)

/-- A representable exclusive end suffices for every fitting request. -/
def Fits64 (s : MSt) : Prop :=
  s.regs 2 < 2^64 ∧ start s + remaining s < 2^64

theorem no_overflow {s : MSt} (h : Fits64 s) (fit : s.regs 2 ≤ remaining s) :
    start s + s.regs 2 < 2^64 ∧
    start s + s.regs 2 + (remaining s - s.regs 2) = start s + remaining s := by
  unfold Fits64 at h
  omega

structure Separate (s : MSt) : Prop where
  sr : s.regs 0 ≠ s.regs 1
  so : s.regs 0 ≠ s.regs 3
  sf : s.regs 0 ≠ s.regs 4
  ro : s.regs 1 ≠ s.regs 3
  rf : s.regs 1 ≠ s.regs 4
  oflag : s.regs 3 ≠ s.regs 4

def Preserved (s t : MSt) : Prop :=
  ∀ i, i < 16 ∨ 18 < i → t.regs i = s.regs i

def Success (s t : MSt) : Prop :=
  t.mem (s.regs 3) = start s ∧ t.mem (s.regs 4) = 1 ∧
  t.mem (s.regs 0) = start s + s.regs 2 ∧
  t.mem (s.regs 1) = remaining s - s.regs 2 ∧
  ∀ j, j ≠ s.regs 0 → j ≠ s.regs 1 → j ≠ s.regs 3 → j ≠ s.regs 4 → t.mem j = s.mem j

def Failure (s t : MSt) : Prop := t.mem = upd s.mem (s.regs 4) 0

private def checkCode : Stmt := .seq (.basic (.ld 16 1)) (.basic (.sub 17 2 16))
private def yesCode : Stmt :=
  .seq (.seq (.seq (.seq (.seq (.seq (.seq (.basic (.ld 18 0)) (.basic (.st 3 18)))
    (.basic (.add 18 18 2))) (.basic (.st 0 18))) (.basic (.sub 16 16 2)))
    (.basic (.st 1 16))) (.basic (.li 17 1))) (.basic (.st 4 17))
private def noCode : Stmt := .seq (.basic (.li 17 0)) (.basic (.st 4 17))

private theorem code : gen carve = .seq checkCode (.ifz 17 yesCode noCode) := rfl

def hitCost := mk 11 2 4 1 0
def missCost := mk 6 1 1 2 0

theorem carve_fit (s : MSt) (d : Separate s) (fit : s.regs 2 ≤ remaining s) :
    ∃ t, Eval (gen carve) s t hitCost ∧ Preserved s t ∧ Success s t := by
  rw [code, show hitCost = scost checkCode + (brC + scost yesCode) by simp_cost]
  have hz : (srun checkCode s).regs 17 = 0 := Nat.sub_eq_zero_of_le fit
  refine ⟨_, .seq (straight_eval checkCode rfl s)
    (.ifz_z hz (straight_eval yesCode rfl _)), ?_, ?_⟩
  · intro i hi
    simp [yesCode, checkCode, srun, execB, upd, show i ≠ 16 by omega,
      show i ≠ 17 by omega, show i ≠ 18 by omega]
  · simp [Success, start, remaining, yesCode, checkCode, srun, execB, upd,
      d.sr, d.sf, d.rf, d.oflag, Ne.symm d.so, Ne.symm d.ro]
    intro j h0 h1 h3 h4
    simp [h0, h1, h3, h4]

theorem carve_miss (s : MSt) (miss : remaining s < s.regs 2) :
    ∃ t, Eval (gen carve) s t missCost ∧ Preserved s t ∧ Failure s t := by
  rw [code, show missCost = scost checkCode + (brC + scost noCode + brC) by simp_cost]
  have hn : (srun checkCode s).regs 17 ≠ 0 := Nat.ne_of_gt (Nat.sub_pos_of_lt miss)
  refine ⟨_, .seq (straight_eval checkCode rfl s)
    (.ifz_nz hn (straight_eval noCode rfl _)), ?_, rfl⟩
  intro i hi
  simp [noCode, checkCode, srun, execB, upd, show i ≠ 16 by omega, show i ≠ 17 by omega]

theorem carve_zero (s : MSt) (d : Separate s) (hz : s.regs 2 = 0) :
    ∃ t, Eval (gen carve) s t hitCost ∧ Success s t ∧
      t.mem (s.regs 0) = start s ∧ t.mem (s.regs 1) = remaining s := by
  obtain ⟨t, he, _, hs⟩ := carve_fit s d (by rw [hz]; exact Nat.zero_le _)
  exact ⟨t, he, hs, by simpa [hz] using hs.2.2.1, by simpa [hz] using hs.2.2.2.1⟩

/-- Exact path costs on the compiled Form ISA, not x86 instruction counts. -/
theorem carve_isa (s : MSt) (d : Separate s) :
    ∃ t, Steps (compile (gen carve)) 0 s (compile (gen carve)).length t
        (if s.regs 2 ≤ remaining s then hitCost else missCost) ∧
      Preserved s t ∧ (if s.regs 2 ≤ remaining s then Success s t else Failure s t) := by
  by_cases fit : s.regs 2 ≤ remaining s
  · obtain ⟨t, he, hp, hs⟩ := carve_fit s d fit
    simp only [ite_eq_left fit]
    exact ⟨t, sys_correct carve he, hp, hs⟩
  · obtain ⟨t, he, hp, hf⟩ := carve_miss s (Nat.lt_of_not_ge fit)
    simp only [ite_eq_right fit]
    exact ⟨t, sys_correct carve he, hp, hf⟩

end FormLang.Sys.KCarve
