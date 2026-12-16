import FormLang.Stage2.ProofDriverBinding

/-! Per-declaration coverage at the caller boundary, before assuming any
checker soundness. A source name has exactly one job, also when it is not
the first member of the final batch. On failure, changing any *unreached*
responses cannot change the prefix, status or transcript. -/
namespace FormLang.Stage2.ProofDriver
open ProofJobs
open ProofSource (Plan)

variable {h : RAM} {io next : Ports} {p : Plan} {big : Bool} {files : ProofGate.Files}
  {m : Module} {j k : Job} {js : List Job} {n : Cells}

private theorem nonempty (valid : j.valid big = true) : ∃ n, n ∈ j.names := by
  simp only [Job.valid,Bool.and_eq_true,decide_eq_true_eq] at valid
  exact List.exists_mem_of_ne_nil _ valid.1.1.2.2.1

private theorem no_alias (unique : (js.flatMap Job.names).Nodup)
    (left : j ∈ js) (right : k ∈ js) (a : n ∈ j.names) (b : n ∈ k.names) : j = k := by
  induction js with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.flatMap_cons,List.nodup_append] at unique
    rcases List.mem_cons.mp left with rfl | l <;> rcases List.mem_cons.mp right with rfl | r
    · rfl
    · exact (unique.2.2 n a n (List.mem_flatMap.mpr ⟨k,r,b⟩) rfl).elim
    · exact (unique.2.2 n b n (List.mem_flatMap.mpr ⟨j,l,a⟩) rfl).elim
    · exact ih unique.2.1 l r

private theorem no_duplicate (unique : (js.flatMap Job.names).Nodup)
    (valid : js.all (Job.valid big) = true) : js.Nodup := by
  induction js with
  | nil => simp
  | cons j js ih =>
    obtain ⟨good,remaining⟩ := Bool.and_eq_true_iff.mp valid
    obtain ⟨name,here⟩ := nonempty good
    rw [List.flatMap_cons,List.nodup_append] at unique
    refine List.nodup_cons.mpr ⟨?_,ih unique.2.1 remaining⟩
    exact fun hit => unique.2.2 name here name (List.mem_flatMap.mpr ⟨j,hit,here⟩) rfl

theorem Input.seen (input : Input h m) (hit : j ∈ (run h io).seen) : j ∈ m.jobs := by
  rcases input.outcome io with ⟨done,_⟩ | ⟨front,failed,back,_,pos,_,_,done⟩
  · rw [done] at hit; exact hit
  · rw [done] at hit
    rw [pos,show front ++ failed :: back = (front ++ [failed]) ++ back by simp]
    exact List.mem_append_left _ hit

/-- On planned inputs the reply key is unambiguous. In particular no job
in the skipped suffix can even be a member of the invocation prefix. -/
theorem Input.no_suffix {front back : List Job} {f : Fault}
    (input : Input h p.emit) (src : ProofGate.From big files p)
    (pos : p.emit.jobs = front ++ j :: back) (first : ∀ k ∈ front, attempt h io k = none)
    (failed : attempt h io j = some f) :
    (run h io).seen.Nodup ∧ ∀ k ∈ back, k ∉ (run h io).seen ∧ ¬Called h io k := by
  obtain ⟨_,plan⟩ := src
  have unique := no_duplicate plan.complete.1 input.jobs.2.2
  have cut : p.emit.jobs = (front ++ [j]) ++ back := by simp [pos]
  rw [cut,List.nodup_append] at unique
  have seen : (run h io).seen = front ++ [j] := by rw [input.fail_stop pos first failed]
  refine ⟨seen.symm ▸ unique.1,?_⟩
  intro k hit
  have missing : k ∉ (run h io).seen := fun prior => unique.2.2 k (seen ▸ prior) k hit rfl
  exact ⟨missing,fun called => missing called.1⟩

/-- An iff quantifying only over source declarations and *actual* calls.
An accepted earlier prefix, even of the correct cardinality for some
other source, cannot account for a single missing name here. -/
theorem Input.by_declaration (input : Input h p.emit) (src : ProofGate.From big files p) :
    verdict h io = 1 ↔ ∀ d ∈ p.source.decls, ∃ j, Called h io j ∧ d.name ∈ j.names ∧
      checked h io j 524287 = 1 ∧ (j.kind = 3 → checked h io j 524286 = j.names.length) := by
  obtain ⟨_,plan⟩ := src
  constructor
  · intro yes d hit
    obtain ⟨j,job,name⟩ := plan.complete.2.2 d hit
    exact ⟨j,(input.all (ProofDriver.verdict_iff.mp yes)).2 j job,name,(input.verdict_iff.mp yes j job).2⟩
  · intro all
    apply input.verdict_iff.mpr
    intro j hit
    obtain ⟨name,hn⟩ := nonempty (List.all_eq_true.mp input.jobs.2.2 j hit)
    have source := plan.names.subset (List.mem_flatMap.mpr ⟨j,hit,hn⟩)
    obtain ⟨d,mem,rfl⟩ := List.mem_map.mp source
    obtain ⟨k,called,owned,ok⟩ := all d mem
    cases no_alias plan.complete.1 hit (input.seen called.1) hn owned
    exact ⟨called.2,ok⟩

private theorem process_congr {a b : Job → Option Fault} {total : Nat}
    (same : ∀ j ∈ (process a total js).seen, a j = b j) :
    process a total js = process b total js := by
  induction js generalizing total with
  | nil => rfl
  | cons j js ih =>
    rw [process] at same ⊢
    rw [process]
    cases eq : a j with
    | none =>
      rw [eq] at same
      obtain ⟨atHead,more⟩ := List.forall_mem_cons.mp same
      rw [←atHead,eq,ih more]
    | some fault =>
      rw [eq] at same
      rw [←same j (.head _),eq]

/-- Fail-stop noninterference: parser RAMs need only match on the reached
prefix. A checker skipped after a parser error can return anything in the
other response function. No guard is imposed on hypothetical later runs. -/
theorem Input.replies (input : Input h m)
    (parse : ∀ j ∈ (run h io).seen, parsed h io j = parsed h next j)
    (check : ∀ j, Called h io j → checked h io j = checked h next j) :
    run h io = run h next ∧ transcript h io m.language = transcript h next m.language := by
  have eq : run h io = run h next := by
    rw [input.agree,input.agree]
    apply process_congr
    rw [←input.agree]
    intro j hit
    by_cases pre : precheck h io j = 0
    · have staged : precheck h next j = precheck h io j := by
        simp only [precheck,frame,←parse _ hit]
        rfl
      simp only [attempt,staged,pre,check _ ⟨hit,pre⟩,parse _ hit]
    · exact before_checker (parse _ hit) pre
  have all (kind : Nat) : frames h io kind = frames h next kind := by
    rw [frames,frames,←eq]
    apply List.map_congr_left
    intro j hit
    simp only [frame,parse j (selected.mp hit).1]
  exact ⟨eq,by rw [transcript,transcript,all,all,all]⟩

end FormLang.Stage2.ProofDriver
