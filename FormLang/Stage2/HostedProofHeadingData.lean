import FormLang.Stage2.HostedProofFrame

/-! The two reads of a job's name list, first to validate and count it and
later to report it, use the same original LF/NUL-terminated host cells. -/
namespace FormLang.Stage2.HostedProof
open SelfHost ProofDriver ProofJobs

variable {h : RAM} {j : Job} {a n : Nat} {name next : Cells} {ns : List Cells}

def heading (ns : List Cells) := [10].intercalate ns ++ [0]

theorem heading_single : heading [name] = name ++ [0] := by simp [heading]

theorem heading_cons : heading (name :: next :: ns) = name ++ 10 :: heading (next :: ns) := by
  unfold heading
  rw [List.intercalate_cons_of_ne_nil (by simp)]
  simp only [List.append_assoc,List.cons_append,List.nil_append]

theorem heading_end : a + 1 + (heading j.names).length = textAt a j := by
  simp only [heading,textAt,Job.heading,List.length_append,List.length_cons,List.length_nil]
  omega

def Letter (x : Nat) : Prop :=
  x = 95 ∨ 48 ≤ x ∧ x ≤ 57 ∨ 65 ≤ x ∧ x ≤ 90 ∨ 97 ≤ x ∧ x ≤ 122

theorem Letter.clean {x} (l : Letter x) : x ≠ 0 ∧ x ≠ 10 := by unfold Letter at l; omega

theorem Context.letters (ctx : Context h j a n) (hit : name ∈ j.names) :
    name ≠ [] ∧ ∀ x ∈ name, Letter x := by
  have valid := ctx.valid
  simp only [Job.valid,Bool.and_eq_true] at valid
  obtain ⟨nonempty,all⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp valid.1.2 name hit)
  refine ⟨fun e => by rw [e] at nonempty; contradiction,fun x hx => ?_⟩
  have ok := List.all_eq_true.mp all x hx
  change decide (x = 95 ∨ 48 ≤ x ∧ x ≤ 57 ∨ 65 ≤ x ∧ x ≤ 90 ∨ 97 ≤ x ∧ x ≤ 122) = true at ok
  unfold Letter
  exact of_decide_eq_true ok

theorem Context.clean (ctx : Context h j a n) (hit : name ∈ j.names) :
    name ≠ [] ∧ ∀ x ∈ name, x ≠ 0 ∧ x ≠ 10 :=
  ⟨(ctx.letters hit).1,fun x hx => ((ctx.letters hit).2 x hx).clean⟩

private theorem info (ctx : Context h j a n) : 3 ≤ j.kind ∧ j.kind ≤ 5 ∧ j.names ≠ [] ∧
    (j.kind = 3 ∨ j.names.length = 1) ∧ j.heading.length ≤ budget (large (h 12012)) + 1 := by
  have valid := ctx.valid
  simp only [Job.valid,Bool.and_eq_true,decide_eq_true_eq] at valid
  obtain ⟨lo,hi,ne,arity,len,_⟩ := valid.1.1
  exact ⟨lo,hi,ne,arity,len⟩

theorem Context.nonempty (ctx : Context h j a n) : j.names ≠ [] := (info ctx).2.2.1

theorem Context.tag (ctx : Context h j a n) : 3 ≤ j.kind ∧ j.kind ≤ 5 :=
  ⟨(info ctx).1,(info ctx).2.1⟩

theorem Context.arity (ctx : Context h j a n) : j.kind = 3 ∨ j.names.length = 1 :=
  (info ctx).2.2.2.1

theorem Context.name_limit (ctx : Context h j a n) :
    textAt a j ≤ a + 1 + budget (large (h 12012)) + 1 := by
  have := (info ctx).2.2.2.2
  unfold textAt
  omega

theorem Context.text_bound (ctx : Context h j a n) : textAt a j < h 12001 := by
  have bound := ctx.hi
  unfold nextAt stopAt at bound
  omega

end FormLang.Stage2.HostedProof
