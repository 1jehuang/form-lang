import FormLang.Sys.Exec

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

abbrev start (s : MSt) := s.mem (s.regs 0)
abbrev remaining (s : MSt) := s.mem (s.regs 1)

/-- A representable exclusive end suffices for every fitting request. -/
def Fits64 (s : MSt) : Prop :=
  s.regs 2 < 2^64 ∧ start s + remaining s < 2^64

theorem no_overflow {s : MSt} (h : Fits64 s) (fit : s.regs 2 ≤ remaining s) :
    start s + s.regs 2 < 2^64 ∧
    start s + s.regs 2 + (remaining s - s.regs 2) = start s + remaining s := by
  refine ⟨Nat.lt_of_le_of_lt (Nat.add_le_add_left fit _) h.2, ?_⟩
  rw [Nat.add_assoc, Nat.add_sub_of_le fit]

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

def checkCode : Stmt := .seq (.basic (.ld 16 1)) (.basic (.sub 17 2 16))
def commitCode (first : Stmt) : Stmt :=
  .seq (.seq (.seq (.seq (.seq (.seq first
    (.basic (.add 18 18 2))) (.basic (.st 0 18))) (.basic (.sub 16 16 2)))
    (.basic (.st 1 16))) (.basic (.li 17 1))) (.basic (.st 4 17))
private def yesCode := commitCode (.seq (.basic (.ld 18 0)) (.basic (.st 3 18)))
def noCode : Stmt := .seq (.basic (.li 17 0)) (.basic (.st 4 17))

/-- Statement witness for KernelCarve.form. Saturating subtraction is zero
exactly on a fit. Only r16 (remaining), r17 (excess/flag), r18 (cursor) are scratch. -/
def carve : Stmt := .seq checkCode (.ifz 17 yesCode noCode)

def hitCost := mk 11 2 4 1 0
def missCost := mk 6 1 1 2 0

private theorem check_eval (s : MSt) : Eval checkCode s
    ⟨upd (upd s.regs 16 (remaining s)) 17 (s.regs 2 - remaining s), s.mem⟩ (scost checkCode) :=
  .seq .basic .basic

-- Let the evaluation rules infer the path cost before comparing its five counts.
private theorem eval_at_cost {code : Stmt} {s t : MSt} {a b : Cost Res}
    (run : Eval code s t a) (cost : a = b) : Eval code s t b := cost ▸ run

private theorem outside_scratch {i : Nat} (h : i < 16 ∨ 18 < i) :
    i ≠ 16 ∧ i ≠ 17 ∧ i ≠ 18 := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> revert h <;> decide

private theorem read_write {f : Nat → Nat} {k v : Nat} : upd f k v k = v :=
  ite_eq_left rfl

private theorem read_other {f : Nat → Nat} {k v i : Nat} (ne : i ≠ k) : upd f k v i = f i :=
  ite_eq_right ne

/-- Both load placements produce this state when the allocation fits. -/
def committed (s : MSt) : MSt :=
  let checked := upd (upd s.regs 16 (remaining s)) 17 (s.regs 2 - remaining s)
  let cursor := upd (upd checked 18 (start s)) 18 (start s + s.regs 2)
  let regs := upd (upd cursor 16 (remaining s - s.regs 2)) 17 1
  let out := upd s.mem (s.regs 3) (start s)
  let advanced := upd out (s.regs 0) (start s + s.regs 2)
  let rest := upd advanced (s.regs 1) (remaining s - s.regs 2)
  let mem := upd rest (s.regs 4) 1
  ⟨regs, mem⟩

theorem committed_spec (s : MSt) (d : Separate s) :
    Preserved s (committed s) ∧ Success s (committed s) := by
  constructor
  · intro i hi
    obtain ⟨h16, h17, h18⟩ := outside_scratch hi
    simp only [committed, read_other h16, read_other h17, read_other h18]
  · dsimp only [Success, committed]
    refine ⟨?_, read_write, ?_, ?_, ?_⟩
    · rw [read_other d.oflag, read_other d.ro.symm, read_other d.so.symm, read_write]
    · rw [read_other d.sf, read_other d.sr, read_write]
    · rw [read_other d.rf, read_write]
    · intro j h0 h1 h3 h4
      rw [read_other h4, read_other h1, read_other h0, read_other h3]

theorem carve_fit (s : MSt) (d : Separate s) (fit : s.regs 2 ≤ remaining s) :
    ∃ t, Eval carve s t hitCost ∧ Preserved s t ∧ Success s t := by
  let checked := upd (upd s.regs 16 (remaining s)) 17 (s.regs 2 - remaining s)
  have hz : checked 17 = 0 := read_write.trans (Nat.sub_eq_zero_of_le fit)
  refine ⟨committed s, ?_, committed_spec s d⟩
  apply eval_at_cost
  · apply Eval.seq (check_eval s)
    apply Eval.ifz_z hz
    repeat' first | apply Eval.seq | exact Eval.basic
  · simp_cost

theorem carve_miss (s : MSt) (miss : remaining s < s.regs 2) :
    ∃ t, Eval carve s t missCost ∧ Preserved s t ∧ Failure s t := by
  let checked := upd (upd s.regs 16 (remaining s)) 17 (s.regs 2 - remaining s)
  let regs := upd checked 17 0
  let mem := upd s.mem (s.regs 4) 0
  have hn : checked 17 ≠ 0 := by
    simpa only [checked, read_write] using Nat.ne_of_gt (Nat.sub_pos_of_lt miss)
  refine ⟨⟨regs, mem⟩, ?_, ?_, rfl⟩
  · apply eval_at_cost
    · exact .seq (check_eval s) (.ifz_nz hn (.seq .basic .basic))
    · simp_cost
  · intro i hi
    obtain ⟨h16, h17, _⟩ := outside_scratch hi
    simp only [regs, checked, read_other h16, read_other h17]

theorem carve_zero (s : MSt) (d : Separate s) (hz : s.regs 2 = 0) :
    ∃ t, Eval carve s t hitCost ∧ Success s t ∧
      t.mem (s.regs 0) = start s ∧ t.mem (s.regs 1) = remaining s := by
  obtain ⟨t, he, _, hs⟩ := carve_fit s d (by rw [hz]; exact Nat.zero_le _)
  exact ⟨t, he, hs, by simpa [hz] using hs.2.2.1, by simpa [hz] using hs.2.2.2.1⟩

/-- Exact path costs on the compiled Form ISA, not x86 instruction counts. -/
theorem carve_isa (s : MSt) (d : Separate s) :
    ∃ t, Steps (compile carve) 0 s (compile carve).length t
        (if s.regs 2 ≤ remaining s then hitCost else missCost) ∧
      Preserved s t ∧ (if s.regs 2 ≤ remaining s then Success s t else Failure s t) := by
  by_cases fit : s.regs 2 ≤ remaining s
  · obtain ⟨t, he, hp, hs⟩ := carve_fit s d fit
    simp only [ite_eq_left fit]
    exact ⟨t, compile_run he, hp, hs⟩
  · obtain ⟨t, he, hp, hf⟩ := carve_miss s (Nat.lt_of_not_ge fit)
    simp only [ite_eq_right fit]
    exact ⟨t, compile_run he, hp, hf⟩

end FormLang.Sys.KCarve
