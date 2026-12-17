import FormLang.Stage2.HostedFilePathScan

/-!
# Slot 20: the tests at `path_end`

The two dot-entry exclusions for publication inspect the original basename,
not the disposable copy. On input the code skips both loads. The last byte
of the scan was a valid in-bounds NUL, even if the basename is empty.
-/
namespace FormLang.Stage2.HostedFile.Path
open HostPort
open HostPath (Parts Through Window Legal pathname)
open Artifact (Bytes)

/-- Which command-5 site is reached first after successful validation. -/
def first (mode : Nat) : Cursor := if mode ≤ 2 then B.pack_path else B.pack_name

private abbrev NotDots (m : Mem) (name p : Nat) : Prop :=
  m name ≠ 46 ∨ (p ≠ name + 1 ∧ (p ≠ name + 2 ∨ m (name + 1) ≠ 46))

private abbrev Accept (t : St) : Prop :=
  t.regs R.p ≠ t.regs R.name ∧ t.regs R.p ≤ t.regs R.name + 255 ∧
    (t.regs R.mode ≤ 2 ∨ NotDots t.mem (t.regs R.name) (t.regs R.p))

private theorem dots_run (t : St) (high : t.regs R.name < 10000000) :
    Run B.dot_name t (if NotDots t.mem (t.regs R.name) (t.regs R.p)
      then B.pack_name else B.halt) t [] := by
  have addr : t.regs R.name < 33554432 := by omega
  have one : t.regs R.name + 1 < 2^64 := by omega
  have two : t.regs R.name + 2 < 2^64 := by omega
  have second : t.regs R.name + 1 < 33554432 := by omega
  by_cases dot : t.mem (t.regs R.name) = 46
  · refine .no' (decide_eq_false (fun ne : t.mem (t.regs R.name) ≠ 46 => ne dot))
      ⟨⟨trivial, addr⟩, trivial⟩ ?_
    by_cases single : t.regs R.p = t.regs R.name + 1
    · rw [ite_eq_right (fun h => (h.resolve_left (fun ne => ne dot)).1 single)]
      exact .yes' (decide_eq_true single) ⟨trivial, trivial, trivial, one⟩ .refl
    refine .no' (decide_eq_false single) ⟨trivial, trivial, trivial, one⟩ ?_
    by_cases pair : t.regs R.p = t.regs R.name + 2
    · refine .no' (decide_eq_false (fun ne : t.regs R.p ≠ t.regs R.name + 2 => ne pair))
        ⟨trivial, trivial, trivial, two⟩ ?_
      by_cases last : t.mem (t.regs R.name + 1) = 46
      · have bad : ¬ NotDots t.mem (t.regs R.name) (t.regs R.p) := by simp [NotDots, dot, pair, last]
        rw [ite_eq_right bad]
        exact .yes' (decide_eq_true last) ⟨⟨⟨trivial, trivial, one⟩, second⟩, trivial⟩ .refl
      rw [ite_eq_left (.inr ⟨single, .inr last⟩)]
      exact .no' (decide_eq_false last) ⟨⟨⟨trivial, trivial, one⟩, second⟩, trivial⟩ (.label .refl)
    rw [ite_eq_left (.inr ⟨single, .inl pair⟩)]
    exact .yes' (decide_eq_true pair) ⟨trivial, trivial, trivial, two⟩ .refl
  rw [ite_eq_left (.inl dot)]
  exact .yes' (decide_eq_true dot) ⟨⟨trivial, addr⟩, trivial⟩ .refl

private theorem guard_run (t : St) (high : t.regs R.name < 10000000) :
    Run B.path_end t (if Accept t then first (t.regs R.mode) else B.halt) t [] := by
  by_cases empty : t.regs R.p = t.regs R.name
  · rw [ite_eq_right (fun h => h.1 empty)]
    exact .yes (decide_eq_true empty) .refl
  refine .no (decide_eq_false empty) ?_
  have inc : t.regs R.name + 255 < 2^64 := by omega
  by_cases long : t.regs R.p > t.regs R.name + 255
  · rw [ite_eq_right (fun h => Nat.not_le.mpr long h.2.1)]
    exact .yes' (decide_eq_true long) ⟨trivial, trivial, trivial, inc⟩ .refl
  refine .no' (decide_eq_false long) ⟨trivial, trivial, trivial, inc⟩ ?_
  have fit := Nat.le_of_not_lt long
  by_cases input : t.regs R.mode ≤ 2
  · rw [ite_eq_left ⟨empty, fit, .inl input⟩, first, ite_eq_left input]
    exact .yes (decide_eq_true input) .refl
  refine .no (decide_eq_false input) ?_
  simp only [Accept, ne_eq, empty, not_false_eq_true, fit, input, true_and, false_or, first, ite_false]
  exact dots_run t high

private theorem notDots_iff {m : Mem} {n : Nat} {bs : Bytes} (words : Through m n bs) :
    NotDots m n (n + bs.length) ↔ bs ≠ [46] ∧ bs ≠ [46, 46] := by
  have dot (b : UInt8) : b.toNat = 46 ↔ b = 46 := UInt8.toNat_inj (b := 46)
  cases bs with
  | nil => rw [Through] at words; simp [NotDots, words]
  | cons b more =>
    rw [Through] at words
    cases more with
    | nil => simp [NotDots, words.1, dot]
    | cons c cs =>
      obtain ⟨head, _, rest⟩ := words
      rw [Through] at rest
      cases cs <;> simp [NotDots, head, rest.1, dot]
      by_cases eq : b = 46 <;> simp [eq]

variable {s t : St} {a : Parts}

theorem Split.name_bounds (h : Split s t a) (window : Window (s.regs R.path) a.raw) :
    100000 ≤ t.regs R.name ∧ t.regs R.name < 10000000 := by
  obtain ⟨low, _, high⟩ := window
  rw [Parts.raw, List.length_append] at high
  rw [h.name]; omega

theorem Split.suffix (h : Split s t a) (words : Through s.mem (s.regs R.path) a.raw)
    (window : Window (s.regs R.path) a.raw) : Through t.mem (t.regs R.name) a.name := by
  have base : Through s.mem (t.regs R.name) a.name := h.name.symm ▸ Through.suffix words
  have low := (h.name_bounds window).1
  rw [HostPath.through_exact] at base ⊢
  refine ⟨base.1, Eq.trans (cells_eq ?_) base.2⟩
  intro i _
  exact h.frame _ (by omega) (by omega)

private theorem Split.guard (h : Split s t a) (words : Through s.mem (s.regs R.path) a.raw)
    (window : Window (s.regs R.path) a.raw) :
    Run B.path_end t (if Legal (s.regs R.mode) a.name then first (s.regs R.mode) else B.halt) t [] := by
  have p : t.regs R.p = t.regs R.name + a.name.length := by
    rw [h.p, h.name, Parts.raw, List.length_append, Nat.add_assoc]
  have test : Accept t ↔ Legal (s.regs R.mode) a.name := by
    simp [Accept, p, h.mode, notDots_iff (h.suffix words window), Legal]
  have run := guard_run t (h.name_bounds window).2
  simp only [test, h.mode] at run
  exact run

inductive Checked (s : St) : Cursor → St → Prop where
  | halt {t : St} (mark : Mark s t)
      (bad : pathname s.mem (s.regs R.path) (s.regs R.mode) = none) : Checked s B.halt t
  | ok {t : St} {a : Parts} (cut : Split s t a)
      (good : pathname s.mem (s.regs R.path) (s.regs R.mode) = some a) :
      Checked s (first (s.regs R.mode)) t

/-- All guards of lines 36..60. No invocation of the host is needed to
reject even the last possible invalid two-byte basename. -/
theorem check (s : St) : ∃ q t, Run B.pathname s q t [] ∧ Checked s q t := by
  obtain ⟨q, t, run, result⟩ := scan s
  cases result with
  | halt mark bad => exact ⟨_, _, run, .halt mark bad⟩
  | @found t a cut words window =>
    have tail := cut.guard words window
    have spec := HostPath.pathname_known (s.regs R.mode) words cut.separated
    by_cases legal : Legal (s.regs R.mode) a.name
    · rw [ite_eq_left legal] at tail
      rw [ite_eq_left ⟨window, legal⟩] at spec
      exact ⟨_, _, run.thenSilent tail, .ok cut spec⟩
    rw [ite_eq_right legal] at tail
    rw [ite_eq_right (fun h => legal h.2)] at spec
    exact ⟨_, _, run.thenSilent tail, .halt cut.toMark spec⟩

end FormLang.Stage2.HostedFile.Path
