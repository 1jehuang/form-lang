import FormLang.Stage2.ModuleGuestTerm
import FormLang.Stage2.ModuleGuestBlocked

/-! Refusal in the imported term copy loop. An `@` anywhere in the original
line takes the bad-import branch before the offending byte is stored. -/
namespace FormLang.Stage2.ModuleGuest.Term
open ProofJobs ProofSource SelfHost SelfHost.Stage1

variable {s : St} {ds : List Decl} {d : Decl}

private theorem copy_to_bad_import {xs : Cells} (data : At s.mem (s.regs R.p) xs)
    (stop : s.regs R.p + xs.length = s.regs R.stop) (sep : s.regs R.terms ≤ s.regs R.p)
    (mode : s.regs R.mode = 1) (bad : 64 ∈ xs) :
    ∃ t, Run B.copy_term s B.bad_import t ∧ ∀ i, i < s.regs R.terms → t.mem i = s.mem i := by
  induction xs generalizing s with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨hd,tl⟩ := At_cons.mp data
    have imp := decide_eq_false (fun h : s.regs R.mode ≠ 1 => h mode)
    by_cases hit : x = 64
    · exact ⟨s,.no imp (.yes (decide_eq_true (hd.trans hit)) .refl),fun _ _ => rfl⟩
    have tail : 64 ∈ xs := (List.mem_cons.mp bad).resolve_left (Ne.symm hit)
    have pos := List.length_pos_iff.mpr (List.ne_nil_of_mem tail)
    rw [List.length_cons] at stop
    have lt : s.regs R.p + 1 < s.regs R.stop := by omega
    have miss : s.mem (s.regs R.p) ≠ 64 := by rw [hd]; exact hit
    let u := Copy.text.next s
    have step : Run B.copy_term s B.copy_term u :=
      .no imp (.no (decide_eq_false miss)
        (.label (.store (.assign (.assign (.yes (decide_eq_true lt) .refl))))))
    have one : Wrote s u (s.regs R.terms) [x] := Wrote.one (by rw [← hd]; rfl)
    have rest : At u.mem (u.regs R.p) xs := one.keep tl (.inr (Nat.succ_le_succ sep))
    have endp : u.regs R.p + xs.length = u.regs R.stop := by
      change s.regs R.p + 1 + xs.length = s.regs R.stop
      omega
    obtain ⟨t,path,frame⟩ := ih rest endp (Nat.succ_le_succ sep) mode tail
    exact ⟨t,step.trans path,fun i lo =>
      (frame i (Nat.lt_succ_of_lt lo)).trans (one.frame i (.inl lo))⟩

/-- Imported term lines containing `@` halt with the bad-import error, including
when the byte occurs inside the line or after a previously copied declaration. -/
theorem blocked (buf : Joined ds s) (src : SourceData d s)
    (ns : (namesText (ds ++ [d])).length ≤ 786432) (ts : (lines (ds ++ [d])).length ≤ 786432)
    (mode : s.regs R.mode = 1) (bad : 64 ∈ d.line) : Blocked B.term s := by
  obtain ⟨u,path,a,p⟩ := copy_name buf src ns ts
  rw [names_snoc,List.length_append] at ns
  rw [lines_snoc,extra_eq,List.length_append,List.length_append] at ts
  have n := buf.namesPtr; have m := buf.termsPtr; have un := a.n; have um := a.m
  have data := a.data src (by omega) (by omega) (by omega)
  have first := data.first
  have words : At u.mem (u.regs R.p) d.line := by rw [p]; exact data.line
  have stop : u.regs R.p + d.line.length = u.regs R.stop := by rw [p,data.stop]
  have imp : u.regs R.mode = 1 := (a.regs _ (by decide) (by decide) (by decide)).trans mode
  obtain ⟨t,run,keep⟩ := copy_to_bad_import words stop (by omega) imp bad
  have low (i : Nat) (h : i ≤ 524287) : t.mem i = s.mem i :=
    (keep i (by omega)).trans (a.frame i (.inl (by omega)) (.inl (by omega)))
  exact Blocked.bad_import.before (path.trans run) (low _ (by decide)) (low _ (by decide))

end FormLang.Stage2.ModuleGuest.Term
