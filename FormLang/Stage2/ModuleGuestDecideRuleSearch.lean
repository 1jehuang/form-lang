import FormLang.Stage2.ModuleGuestBlocked
import FormLang.Stage2.ModuleGuestRuleSearch

/-! Failure of `findRule` can stop at three different guards. The statement
can be all spaces, the next `by` window can be too short, or a candidate
can have only spaces after it. A nonempty but unknown tag instead restores
the split position and advances the search by one byte. -/
namespace FormLang.Stage2.ModuleGuest.Rules
open ProofJobs ProofSource SelfHost SelfHost.Stage1

variable {s : St} {xs seen : Cells} {prev : Nat}

private theorem emptySpaces (rule : Bool) (empty : strip xs = [])
    (data : At s.mem (s.regs R.p) xs) (stop : s.regs R.p + xs.length = s.regs R.stop) :
    Blocked (spaceTest rule) s := by
  induction xs generalizing s with
  | nil =>
    have done : s.regs R.p ≥ s.regs R.stop := Nat.le_of_eq stop.symm
    cases rule <;> exact (Blocked.invalid (s := s)).same (.yes (decide_eq_true done) .refl) rfl
  | cons c xs ih =>
    by_cases small : c ≤ 32
    case neg => simp [strip,space,small] at empty
    have eq : strip (c :: xs) = strip xs := by simp [strip,space,small]
    rw [eq] at empty
    obtain ⟨hd,tl⟩ := At_cons.mp data
    rw [List.length_cons] at stop
    have live : ¬ s.regs R.p ≥ s.regs R.stop := by omega
    let u := setReg s R.p (s.regs R.p + 1)
    have step : Run (spaceTest rule) s (spaceTest rule) u := by
      cases rule
      · exact .no (decide_eq_false live) (.no (decide_eq_false
          (show ¬ s.mem (s.regs R.p) > 32 by omega)) (.assign (.jump .refl)))
      · exact .no (decide_eq_false live) (.yes (decide_eq_true
          (show s.mem (s.regs R.p) ≤ 32 by omega)) (.assign .refl))
    exact (ih (s := u) empty tl
      (by change s.regs R.p + 1 + xs.length = s.regs R.stop; omega)).same step rfl

private theorem emptyTag (empty : strip xs = []) (data : At s.mem (s.regs R.p + 3) xs)
    (stop : s.regs R.p + 3 + xs.length = s.regs R.stop) : Blocked B.marker s := by
  let mark := setReg s R.split (s.regs R.p)
  let u := setReg (setReg mark R.p (s.regs R.p + 2)) R.p (s.regs R.p + 3)
  have beginTag : Run B.marker s (spaceTest true) u := .assign (.assign (.label (.assign .refl)))
  exact (emptySpaces (s := u) true empty data stop).same beginTag rfl

private theorem shortWindow (short : s.regs R.p + 4 ≥ s.regs R.stop) : Blocked B.by s := by
  let u := setReg s R.p (s.regs R.p + 1)
  exact (Blocked.invalid (s := u)).same (.assign (.yes (decide_eq_true short) .refl)) rfl

private theorem missProbe (miss : marker (prev :: seen) xs = none)
    (ok : ∀ c ∈ xs, c ≤ 127) (line : s.regs R.line < s.regs R.p)
    (left : s.mem (s.regs R.p) = prev) (data : At s.mem (s.regs R.p + 1) xs)
    (stop : s.regs R.p + 1 + xs.length = s.regs R.stop) :
    Blocked B.by s ∨ ∃ t, Probe B.by s t (s.regs R.p + 1) none := by
  by_cases live : s.regs R.p + 4 < s.regs R.stop
  case neg => exact .inl (shortWindow (Nat.le_of_not_gt live))
  obtain ⟨a,b,sep,tail,rfl⟩ : ∃ a b sep tail, xs = a :: b :: sep :: tail := by
    have len : 3 < xs.length := by omega
    match xs with
    | [] | [_] | [_,_] => simp at len
    | a :: b :: sep :: tail => exact ⟨a,b,sep,tail,rfl⟩
  rcases probeWindow (seen := seen) live ok line left data stop with out | ⟨empty,path⟩
  · rw [miss] at out
    exact .inr out
  · let u := setReg s R.p (s.regs R.p + 1)
    have rest := (At_cons.mp (At_cons.mp (At_cons.mp data).2).2).2
    simp only [List.length_cons] at stop
    have limit : s.regs R.p + 4 + tail.length = s.regs R.stop := by omega
    exact .inl ((emptyTag (s := u) empty rest limit).same path rfl)

private theorem missLoop (miss : findRule (prev :: seen) xs = none)
    (ok : ∀ c ∈ xs, c ≤ 127) (line : s.regs R.line < s.regs R.p)
    (left : s.mem (s.regs R.p) = prev) (data : At s.mem (s.regs R.p + 1) xs)
    (stop : s.regs R.p + 1 + xs.length = s.regs R.stop) : Blocked B.by s := by
  induction xs generalizing prev seen s with
  | nil => exact shortWindow (by simp at stop; omega)
  | cons c xs ih =>
    rw [findRule] at miss
    split at miss
    · contradiction
    rename_i no
    have absent : marker (prev :: seen) (c :: xs) = none := by
      simpa [Option.isSome_iff_ne_none] using no
    rcases missProbe absent ok line left data stop with done | ⟨u,out⟩
    · exact done
    have ptr : u.regs R.p = s.regs R.p + 1 := out.post
    obtain ⟨hd,tl⟩ := At_cons.mp data
    rw [List.length_cons] at stop
    have next := ih (s := u) miss (List.forall_mem_cons.mp ok).2
      (by rw [out.frame.line,ptr]; omega) (by rwa [out.frame.mem,ptr])
      (by rwa [out.frame.mem,ptr]) (by rw [out.frame.stop,ptr]; omega)
    exact next.same out.run out.frame.mem

/-- An exhausted source search leads to the guest's invalid-input stop,
including a possible all-whitespace statement or unfinished `by`. -/
theorem exhausted (miss : findRule [] (strip xs) = none)
    (ok : ∀ c ∈ xs, c ≤ 127) (line : s.regs R.line < s.regs R.p)
    (data : At s.mem (s.regs R.p) xs) (stop : s.regs R.p + xs.length = s.regs R.stop) :
    Blocked B.statement_space s := by
  by_cases empty : strip xs = []
  · exact emptySpaces false empty data stop
  obtain ⟨u,sp⟩ := spaces false empty data stop
  let v := setReg u R.target (u.regs R.p)
  have path : Run B.statement_space s B.by v := sp.run.trans (.assign (.label .refl))
  have later : v.regs R.line < v.regs R.p := by
    change u.regs R.line < u.regs R.p
    rw [sp.regs _ (by decide)]
    exact Nat.lt_of_lt_of_le line sp.pos
  have bytes : At v.mem (v.regs R.p) (strip xs) := sp.data
  have limit : v.regs R.p + (strip xs).length = v.regs R.stop := sp.stop
  have small := strip_ok ok
  obtain ⟨c,tail,eq⟩ := List.exists_cons_of_ne_nil empty
  rw [eq] at miss bytes limit small
  rw [findRule] at miss
  split at miss
  · contradiction
  obtain ⟨hd,tl⟩ := At_cons.mp bytes
  rw [List.length_cons] at limit
  have done := missLoop (s := v) miss (List.forall_mem_cons.mp small).2 later hd tl (by omega)
  exact done.same path sp.mem

end FormLang.Stage2.ModuleGuest.Rules
