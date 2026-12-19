import FormLang.Stage2.HostedProofHeadingLoop

/-! The nonempty `next_job` edge. Both the kind and the name data come
from the original wire as preserved by all earlier service calls. -/
namespace FormLang.Stage2.HostedProof.Heading
open SelfHost SelfHost.Stage1 ProofDriver ProofJobs

variable {h : RAM} {j : Job} {a n : Nat} {s : St}

private def select (s : St) (k : Nat) :=
  let t := store (setReg s R.kind k) 12007 k
  let t := setReg t R.names (s.regs R.job + 1)
  setReg (setReg t R.p (s.regs R.job + 1)) R.count 0

private theorem read (ctx : Context h j a n) (pre : Next h a n s) :
    Run B.read_kind s B.name (select s j.kind) [] := by
  have first := (At_append.mp (ctx.at_mem pre.keep)).1
  rw [Job.heading,At_cons] at first
  have kind : s.mem (s.regs R.job) = j.kind := by rw [pre.job]; exact first.1
  have hi := ctx.text_bound
  have limit := ctx.layout.end_bound
  unfold textAt at hi
  have small : s.regs R.job < 33554432 := by rw [pre.job]; omega
  have inc : s.regs R.job + 1 < 2^64 := by omega
  refine Run.assign ⟨trivial,small⟩ ?_
  change Run B.read_kind.tail (setReg s R.kind (s.mem (s.regs R.job))) _ _ _
  rw [kind]
  refine Run.store (show 12007 ≠ 9999 by decide) trivial trivial (show 12007 < 33554432 by decide) ?_
  exact Run.no (decide_eq_false (Nat.not_lt.mpr ctx.tag.1)) trivial trivial
    (Run.no (decide_eq_false (Nat.not_lt.mpr ctx.tag.2)) trivial trivial
      (Run.assign ⟨trivial,trivial,inc⟩ (Run.assign trivial (Run.assign trivial (Run.label Run.refl)))))

private theorem select_inv (pre : Next h a n s) : Selected h j a n (select s j.kind) := by
  refine ⟨pre.keep.transport ?_,pre.clear.transport ?_,pre.regs.transport ?_,rfl,
    congrArg (· + 1) pre.job,rfl⟩
  · intro i hi
    unfold Protected at hi
    exact ite_eq_right (show i ≠ 12007 by omega)
  · intro i hi
    exact ite_eq_right (show i ≠ 12007 by omega)
  · intro r hr
    have count : r ≠ R.count := by rintro rfl; revert hr; decide
    have pos : r ≠ R.p := by rintro rfl; revert hr; decide
    have names : r ≠ R.names := by rintro rfl; revert hr; decide
    have kind : r ≠ R.kind := by rintro rfl; revert hr; decide
    exact (ite_eq_right count).trans ((ite_eq_right pos).trans
      ((ite_eq_right names).trans (ite_eq_right kind)))

/-- The nonempty job starts by writing the malformed-input default. A
validated heading and declaration count always reach the payload reset. -/
theorem next (ctx : Context h j a n) (pre : Next h a n s) :
    ∃ t, Run B.next_job s B.payload t [] ∧ Payload h j a n t ∧ SameResults s.mem t.mem := by
  let u := store s 12006 1
  have same : Next h a n u := by
    refine ⟨pre.keep.transport ?_,pre.clear.transport ?_,pre.regs.transport (fun _ _ => rfl),pre.job⟩
    · intro i hi
      unfold Protected at hi
      exact ite_eq_right (show i ≠ 12006 by omega)
    · intro i hi
      exact ite_eq_right (show i ≠ 12006 by omega)
  have notDone : s.regs R.job ≠ s.regs R.end := by
    rw [pre.job,pre.regs.end]
    have hi := ctx.text_bound
    unfold textAt at hi
    omega
  have start : Run B.next_job s B.read_kind u [] :=
    Run.store (show 12006 ≠ 9999 by decide) trivial trivial (show 12006 < 33554432 by decide)
      (Run.no (decide_eq_false notDone) trivial trivial Run.refl)
  have sel := select_inv (j := j) same
  have pos : (select u j.kind).regs R.p = a + 1 := sel.names
  obtain ⟨t,tail,ready,mem⟩ := loop ctx sel ctx.nonempty (fun _ hit => hit)
    (by rw [pos]; exact ctx.names sel.keep) (by rw [pos,heading_end]) (Nat.zero_add _)
  refine ⟨t,start.thenSilent ((read ctx same).thenSilent tail),ready,?_⟩
  intro i hi
  unfold ResultCell at hi
  rw [mem]
  exact (ite_eq_right (show i ≠ 12007 by omega)).trans (ite_eq_right (show i ≠ 12006 by omega))

end FormLang.Stage2.HostedProof.Heading
