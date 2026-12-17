import FormLang.Stage2.ModuleGuestRuleTag

/-! The byte before a candidate is still under `p` on entry to `by`.
A successful source search supplies enough lookahead even at a candidate
whose following word is unrecognized. It also rules out a whitespace-only
suffix at any call of the keyword scanner. -/
namespace FormLang.Stage2.ModuleGuest.Rules
open ProofJobs ProofSource SelfHost SelfHost.Stage1

variable {s : St} {xs seen rev suffix : Cells} {prev a b sep : Nat}

private theorem marker_room (hit : (marker seen xs).isSome) :
    ∃ a b sep tail, xs = a :: b :: sep :: tail ∧ strip tail ≠ [] := by
  unfold marker at hit
  split at hit <;> try contradiction
  rename_i sep tail
  split at hit <;> try contradiction
  refine ⟨98,121,sep,tail,rfl,?_⟩
  intro empty
  unfold tag at hit
  rw [empty] at hit
  contradiction

private theorem room (found : findRule seen xs = some (rev,suffix)) :
    ∃ a b sep tail, xs = a :: b :: sep :: tail ∧ strip tail ≠ [] := by
  induction xs generalizing seen with
  | nil => contradiction
  | cons c xs ih =>
    rw [findRule] at found
    split at found
    · exact marker_room (seen := seen) (by assumption)
    · obtain ⟨a,b,sep,tail,rfl,ne⟩ := ih found
      refine ⟨c,a,b,sep :: tail,rfl,?_⟩
      by_cases small : sep ≤ 32 <;> simp [strip,space,small] at ne ⊢ <;> assumption

private abbrev Candidate (prev a b sep : Nat) :=
  a = 98 ∧ b = 121 ∧ sep ≤ 32 ∧ (prev ≤ 32 ∨ prev = 41)

private theorem marker_eq : marker (prev :: seen) (a :: b :: sep :: xs) =
    if Candidate prev a b sep then tag xs else none := by
  unfold marker
  split
  · rename_i eq
    cases eq
    simp [Candidate]
  · rename_i different
    symm
    apply ite_eq_right
    rintro ⟨rfl,rfl,_⟩
    exact different sep xs rfl

private theorem test (left : s.mem (s.regs R.p) = prev)
    (first : s.mem (s.regs R.p + 1) = a) (second : s.mem (s.regs R.p + 2) = b)
    (third : s.mem (s.regs R.p + 3) = sep) (room : s.regs R.p + 4 < s.regs R.stop) :
    Run B.by s (if Candidate prev a b sep then B.marker else B.by)
      (setReg s R.p (s.regs R.p + 1)) := by
  have before : s.mem (s.regs R.p + 1 - 1) = prev := by simpa using left
  refine .assign (.no (decide_eq_false (Nat.not_le_of_gt room)) ?_)
  by_cases ha : a = 98
  case neg =>
    rw [ite_eq_right (fun hit => ha hit.1)]
    exact .yes (decide_eq_true (show s.mem (s.regs R.p + 1) ≠ 98 by omega)) .refl
  refine .no (decide_eq_false (not_not_intro (first.trans ha))) ?_
  by_cases hb : b = 121
  case neg =>
    rw [ite_eq_right (fun hit => hb hit.2.1)]
    exact .yes (decide_eq_true (show s.mem (s.regs R.p + 2) ≠ 121 by omega)) .refl
  refine .no (decide_eq_false (not_not_intro (second.trans hb))) ?_
  by_cases hs : sep ≤ 32
  case neg =>
    rw [ite_eq_right (fun hit => hs hit.2.2.1)]
    exact .yes (decide_eq_true (show s.mem (s.regs R.p + 3) > 32 by omega)) .refl
  refine .no (decide_eq_false (show ¬ s.mem (s.regs R.p + 3) > 32 by omega)) ?_
  by_cases small : prev ≤ 32
  · rw [ite_eq_left ⟨ha,hb,hs,.inl small⟩]
    exact .yes (decide_eq_true (show s.mem (s.regs R.p + 1 - 1) ≤ 32 by omega)) .refl
  refine .no (decide_eq_false (show ¬ s.mem (s.regs R.p + 1 - 1) ≤ 32 by omega)) ?_
  by_cases close : prev = 41
  · rw [ite_eq_left ⟨ha,hb,hs,.inr close⟩]
    exact .no (decide_eq_false (not_not_intro (before.trans close))) (.label .refl)
  · rw [ite_eq_right (fun hit => close (hit.2.2.2.resolve_left small))]
    exact .yes (decide_eq_true (show s.mem (s.regs R.p + 1 - 1) ≠ 41 by omega)) .refl

/-- A full lookahead window either gives the source marker result, or
enters the marker's space loop with no keyword left to read. -/
theorem probeWindow (live : s.regs R.p + 4 < s.regs R.stop)
    (ok : ∀ c ∈ a :: b :: sep :: xs, c ≤ 127) (line : s.regs R.line < s.regs R.p)
    (left : s.mem (s.regs R.p) = prev) (data : At s.mem (s.regs R.p + 1) (a :: b :: sep :: xs))
    (stop : s.regs R.p + 1 + (a :: b :: sep :: xs).length = s.regs R.stop) :
    (∃ t, Probe B.by s t (s.regs R.p + 1) (marker (prev :: seen) (a :: b :: sep :: xs))) ∨
    (strip xs = [] ∧ Run B.by s B.marker (setReg s R.p (s.regs R.p + 1))) := by
  obtain ⟨first,bytes⟩ := At_cons.mp data
  obtain ⟨second,bytes⟩ := At_cons.mp bytes
  obtain ⟨third,rest⟩ := At_cons.mp bytes
  have path := test left first second third live
  let u := setReg s R.p (s.regs R.p + 1)
  have frame : Frame s u := ⟨rfl,fun _ p _ _ _ _ => ite_eq_right p⟩
  rw [marker_eq]
  split
  · rename_i hit
    rw [ite_eq_left hit] at path
    by_cases empty : strip xs = []
    · exact .inr ⟨empty,path⟩
    simp only [List.length_cons] at stop
    simp only [List.forall_mem_cons] at ok
    obtain ⟨t,out⟩ := readTag (s := u) empty ok.2.2.2
      (Nat.lt_succ_of_lt line) rest (by change s.regs R.p + 4 + xs.length = s.regs R.stop; omega)
    exact .inl ⟨t,out.prepend path frame⟩
  · rename_i miss
    rw [ite_eq_right miss] at path
    exact .inl ⟨u,path,frame,rfl⟩

private theorem probe (found : findRule (prev :: seen) xs = some (rev,suffix))
    (ok : ∀ c ∈ xs, c ≤ 127) (line : s.regs R.line < s.regs R.p)
    (left : s.mem (s.regs R.p) = prev) (data : At s.mem (s.regs R.p + 1) xs)
    (stop : s.regs R.p + 1 + xs.length = s.regs R.stop) :
    ∃ t, Probe B.by s t (s.regs R.p + 1) (marker (prev :: seen) xs) := by
  obtain ⟨a,b,sep,tail,rfl,ne⟩ := room found
  have live : s.regs R.p + 4 < s.regs R.stop := by
    have nonempty : tail ≠ [] := by intro eq; apply ne; rw [eq]; rfl
    have len := List.length_pos_iff.mpr nonempty
    simp only [List.length_cons] at stop
    omega
  exact (probeWindow live ok line left data stop).resolve_right (fun h => ne h.1)

private theorem loop (found : findRule (prev :: seen) xs = some (rev,suffix))
    (ok : ∀ c ∈ xs, c ≤ 127) (line : s.regs R.line < s.regs R.p)
    (left : s.mem (s.regs R.p) = prev) (data : At s.mem (s.regs R.p + 1) xs)
    (stop : s.regs R.p + 1 + xs.length = s.regs R.stop) :
    ∃ t, Probe B.by s t (s.regs R.stop - suffix.length) (marker rev suffix) := by
  induction xs generalizing prev seen s with
  | nil => contradiction
  | cons c xs ih =>
    obtain ⟨u,out⟩ := probe found ok line left data stop
    rw [findRule] at found
    split at found
    · cases found
      rw [←stop,Nat.add_sub_cancel]
      exact ⟨u,out⟩
    · rename_i miss
      have no : marker (prev :: seen) (c :: xs) = none := by
        cases h : marker (prev :: seen) (c :: xs) <;> simp [h] at miss ⊢
      rw [no] at out
      have ptr : u.regs R.p = s.regs R.p + 1 := out.post
      obtain ⟨hd,tl⟩ := At_cons.mp data
      rw [List.length_cons] at stop
      obtain ⟨t,next⟩ := ih (s := u) found (List.forall_mem_cons.mp ok).2
        (by rw [out.frame.line,ptr]; omega) (by rwa [out.frame.mem,ptr])
        (by rwa [out.frame.mem,ptr]) (by rw [out.frame.stop,ptr]; omega)
      rw [out.frame.stop] at next
      exact ⟨t,next.prepend out.run out.frame⟩

/-- A bare initial `by` is not a delimiter. The source sentinel 127
and the guest's increment before the first test implement the same skip. -/
theorem search (found : findRule [] xs = some (rev,suffix))
    (ok : ∀ c ∈ xs, c ≤ 127) (line : s.regs R.line < s.regs R.p)
    (data : At s.mem (s.regs R.p) xs) (stop : s.regs R.p + xs.length = s.regs R.stop) :
    ∃ t, Probe B.by s t (s.regs R.stop - suffix.length) (marker rev suffix) := by
  cases xs with
  | nil => contradiction
  | cons c xs =>
    have first : marker [] (c :: xs) = none := by
      unfold marker
      split <;> simp
    rw [findRule,first] at found
    obtain ⟨hd,tl⟩ := At_cons.mp data
    rw [List.length_cons] at stop
    exact loop (seen := []) (prev := c) found (List.forall_mem_cons.mp ok).2 line hd tl (by omega)

end FormLang.Stage2.ModuleGuest.Rules
