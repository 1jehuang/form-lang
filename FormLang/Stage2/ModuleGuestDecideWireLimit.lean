import FormLang.Stage2.ProofPlan

/-! Regression for the one spare LF in `ModuleGuest.wire_valid`. This
concerns the normalized section parser, not import resolution. Its two
`def` rows are syntactic declarations, not checked term derivations. -/
namespace FormLang.Stage2.ModuleGuest.Wire
open ProofJobs ProofSource

private def left (n : Nat) : Decl :=
  ⟨[97],[100,101,102,32,97,58] ++ List.replicate n 65,.term⟩
private def right : Decl := ⟨[98],ascii "def b:",.term⟩
private def pair (n : Nat) : Plan :=
  ⟨⟨[],[left n],[right]⟩,[⟨left n,[]⟩,⟨right,[]⟩]⟩

private theorem pair_parsed (n : Nat) (full : (left n).line.length + right.line.length = 786432) :
    Parsed true (left n).line right.line (pair n).source := by
  have pad : (List.replicate n 65).all allowed = true := by
    apply List.all_eq_true.mpr
    intro c h
    rw [(List.mem_replicate.mp h).2]; decide
  have clean : (left n).line.contains 64 = false := by
    apply Bool.eq_false_iff.mpr
    simp [left,List.mem_replicate]
  constructor
  · simp only [spanOK,Bool.and_eq_true,decide_eq_true_eq,full]
    refine ⟨⟨by decide,?_⟩,by decide⟩
    simp only [left,List.all_append,pad,Bool.and_true]; decide
  · change (true && (true && !(left n).line.contains 64 && true) && true) = true
    rw [clean]; rfl
  · have nl : 10 ∉ (left n).line := by simp [left,List.mem_replicate]
    rw [rows,show (left n).line.isEmpty = false from rfl,List.splitOn_eq_singleton nl]
    rfl
  · rfl
  · exact fun _ h => by cases h
  · exact List.forall_mem_cons.mpr ⟨rfl,List.forall_mem_cons.mpr ⟨rfl,by simp⟩⟩

/-- At a full input span, a single LF between the two sections pushes the
term payload over budget despite the total wire and logic payload guards. -/
theorem separator_limit : ∃ (imp root : Cells) (p : Plan),
    imp.length + root.length = 786432 ∧ Parsed true imp root p.source ∧
    Scoped [] p.source.decls p.assigned ∧ p.emit.bytes.length ≤ 1048576 ∧
    (∀ x ∈ p.assigned, ∀ l, x.decl.rule = .logic l → (l.payload x.premises).length ≤ 262144) ∧
    p.emit.valid true p.n = false := by
  -- Keep the padding symbolic: the proof never reduces a long byte list.
  obtain ⟨n,eq⟩ : ∃ n : Nat, 6 + n + 6 = 786432 := ⟨786420,by decide⟩
  have full : (left n).line.length + right.line.length = 786432 := by
    simp only [left,List.length_append,List.length_replicate]; exact eq
  let text := [10].intercalate [(left n).line,right.line]
  have len : text.length = 786433 := by
    rw [show text = _ from List.intercalate_cons_cons, List.intercalate_singleton,
      List.length_append,List.length_append,List.length_singleton]
    omega
  have emit : (pair n).emit = ⟨1,[],[⟨3,[[97],[98]],text⟩]⟩ := rfl
  refine ⟨_,_,pair n,full,pair_parsed n full,.cons rfl (.cons rfl (.nil _)),?_,?_,?_⟩
  · rw [emit]
    simp only [Module.bytes,Module.fields,fields,Job.heading,List.intercalate_cons_cons,
      List.intercalate_singleton,List.length_append,len]
    decide
  · simp [pair,left,right]
  · rw [emit]
    apply Bool.eq_false_iff.mpr
    intro valid
    simp only [Module.valid,List.all_cons,Job.valid,Bool.and_eq_true,decide_eq_true_eq,
      len,budget,ite_true] at valid
    omega

end FormLang.Stage2.ModuleGuest.Wire
