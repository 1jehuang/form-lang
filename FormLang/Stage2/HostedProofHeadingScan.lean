import FormLang.Stage2.HostedProofHeadingData

/-! `letter` consumes a nonempty identifier and reaches `name_end` with
its exact delimiter, leaving `p` on that delimiter. Every character,
including the last NUL, passes both pointer checks before it is loaded. -/
namespace FormLang.Stage2.HostedProof.Heading
open ProofJobs SelfHost SelfHost.Stage1

variable {s : St} {w : Cells} {z : Nat}

private theorem classify (ok : Letter (s.regs R.ch)) : Run B.validate_letter s B.advance s [] := by
  let x := s.regs R.ch
  change x = 95 ∨ 48 ≤ x ∧ x ≤ 57 ∨ 65 ≤ x ∧ x ≤ 90 ∨ 97 ≤ x ∧ x ≤ 122 at ok
  by_cases under : x = 95
  · exact Run.yes (l := .advance) (decide_eq_true under) trivial trivial Run.refl
  refine Run.no (decide_eq_false under) trivial trivial ?_
  refine Run.no (decide_eq_false (show ¬ x < 48 by omega)) trivial trivial ?_
  by_cases digit : x ≤ 57
  · exact Run.yes (l := .advance) (decide_eq_true digit) trivial trivial Run.refl
  refine Run.no (decide_eq_false digit) trivial trivial ?_
  refine Run.no (decide_eq_false (show ¬ x < 65 by omega)) trivial trivial ?_
  by_cases upper : x ≤ 90
  · exact Run.yes (l := .advance) (decide_eq_true upper) trivial trivial Run.refl
  refine Run.no (decide_eq_false upper) trivial trivial ?_
  refine Run.no (decide_eq_false (show ¬ x < 97 by omega)) trivial trivial ?_
  exact Run.no (decide_eq_false (show ¬ x > 122 by omega)) trivial trivial (Run.label Run.refl)

private theorem guard (p : s.regs R.p < s.regs R.end)
    (room : s.regs R.p ≤ s.regs R.names + s.regs R.budget)
    (small : s.regs R.names + s.regs R.budget < 2^64) : Run B.letter s B.read_letter s [] :=
  Run.no (decide_eq_false (Nat.not_le.mpr p)) trivial trivial
    (Run.no (decide_eq_false (Nat.not_lt.mpr room)) trivial ⟨trivial,trivial,small⟩ Run.refl)

def fetch (s : St) := setReg s R.ch (s.mem (s.regs R.p))
def bump (s : St) := setReg (fetch s) R.p (s.regs R.p + 1)

private theorem advance (ok : Letter (s.mem (s.regs R.p))) (rd : s.regs R.p < 33554432) :
    Run B.read_letter s B.letter (bump s) [] := by
  let t := fetch s
  have next : s.regs R.p + 1 < 2^64 := by omega
  have hit : Letter (t.regs R.ch) := ok
  have moved : Run B.advance t B.letter (bump s) [] :=
    Run.assign ⟨trivial,trivial,next⟩ (Run.jump (l := .letter) Run.refl)
  exact Run.assign ⟨trivial,rd⟩ (Run.no (decide_eq_false hit.clean.1) trivial trivial
    (Run.no (decide_eq_false hit.clean.2) trivial trivial ((classify hit).thenSilent moved)))

private theorem delimiter (delim : s.mem (s.regs R.p) = 0 ∨ s.mem (s.regs R.p) = 10)
    (rd : s.regs R.p < 33554432) : Run B.read_letter s B.name_end (fetch s) [] := by
  refine Run.assign ⟨trivial,rd⟩ ?_
  rcases delim with nul | lf
  · exact Run.yes (l := .name_end) (decide_eq_true nul) trivial trivial Run.refl
  have nz : s.mem (s.regs R.p) ≠ 0 := by omega
  exact Run.no (decide_eq_false nz) trivial trivial
    (Run.yes (l := .name_end) (decide_eq_true lf) trivial trivial Run.refl)

theorem scan (data : At s.mem (s.regs R.p) (w ++ [z])) (delim : z = 0 ∨ z = 10)
    (letters : ∀ x ∈ w, Letter x) (inside : s.regs R.p + w.length < s.regs R.end)
    (cap : s.regs R.p + w.length ≤ s.regs R.names + s.regs R.budget)
    (limit : s.regs R.end ≤ 16777216) (small : s.regs R.names + s.regs R.budget < 2^64) :
    ∃ t, Run B.letter s B.name_end t [] ∧ t.mem = s.mem ∧
      t.regs R.p = s.regs R.p + w.length ∧ t.regs R.ch = z ∧
      ∀ r, r ≠ R.p → r ≠ R.ch → t.regs r = s.regs r := by
  induction w generalizing s with
  | nil =>
    have first := guard inside cap small
    have eq := (At_cons.mp data).1
    have rd : s.regs R.p < 33554432 := by simp only [List.length_nil,Nat.add_zero] at inside; omega
    have last := delimiter (s := s) (by rw [eq]; exact delim) rd
    refine ⟨_,first.thenSilent last,rfl,rfl,eq,?_⟩
    exact fun _ _ hc => ite_eq_right hc
  | cons x xs ih =>
    rw [List.cons_append,At_cons] at data
    rw [List.length_cons] at inside cap ⊢
    obtain ⟨head,more⟩ := List.forall_mem_cons.mp letters
    have ok : Letter (s.mem (s.regs R.p)) := data.1.symm ▸ head
    have first := (guard (s := s) (by omega) (by omega) small).thenSilent (advance ok (by omega))
    have step : (bump s).regs R.p = s.regs R.p + 1 := rfl
    obtain ⟨t,path,mem,pos,eq,rest⟩ := ih (s := bump s) data.2 more
      (show s.regs R.p + 1 + xs.length < s.regs R.end by omega)
      (show s.regs R.p + 1 + xs.length ≤ s.regs R.names + s.regs R.budget by omega) limit small
    rw [step] at pos
    refine ⟨t,first.thenSilent path,mem,by omega,eq,?_⟩
    intro r hp hc
    rw [rest r hp hc]
    simp only [bump,fetch,setReg,HostPort.setReg,ite_eq_right hp,ite_eq_right hc]

end FormLang.Stage2.HostedProof.Heading
