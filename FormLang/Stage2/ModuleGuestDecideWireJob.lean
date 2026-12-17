import FormLang.Stage2.ModuleGuestLayout

/-! Byte validity of one specialized job, before any global plan exists.
Only parser facts about the current line and the bytes of earlier goals
are needed. In particular the tactic suffix is the actual suffix after
consuming `use` commands, with semicolons preserved. -/
namespace FormLang.Stage2.ModuleGuest
open ProofJobs ProofSource

namespace Wire

variable {d : Decl} {l : Logic} {gs : List Cells}

/-- The reporting-name character test agrees with the declaration scanner. -/
theorem report_name (parsed : read d.line = some d) :
    (!d.name.isEmpty && d.name.all identChar) = true := by
  obtain ⟨_,_,ne,_,hd,_⟩ := read_exact parsed
  refine Bool.and_eq_true_iff.mpr ⟨by simp [ne],?_⟩
  rw [(name_span hd).2.1]
  exact List.all_takeWhile

private theorem strip_subset (xs : Cells) : strip xs ⊆ xs := by
  intro c mem
  have h := List.mem_append_right (xs.takeWhile space) mem
  rwa [show xs.takeWhile space ++ strip xs = xs from List.takeWhile_append_dropWhile] at h

private theorem args_subset {rev suffix args : Cells}
    (hit : marker rev suffix = some (4,args)) : args ⊆ suffix := by
  unfold marker at hit
  split at hit <;> try contradiction
  split at hit <;> try contradiction
  unfold tag at hit
  dsimp only at hit
  split at hit
  · cases hit
  split at hit
  · cases hit
  split at hit <;> cases hit
  exact fun _ h => .tail _ (.tail _ (.tail _ (strip_subset _ (List.mem_of_mem_drop h))))

private theorem script_subset {parts names script} (cmd : Uses parts names script) :
    script ⊆ [59].intercalate parts := by
  induction cmd with
  | @done part parts _ _ =>
    cases parts with
    | nil => simpa using strip_subset part
    | cons p ps =>
      rw [List.intercalate_cons_cons,List.intercalate_cons_cons,List.append_assoc,List.append_assoc]
      intro c h
      exact List.mem_append.mpr ((List.mem_append.mp h).imp_left fun m => strip_subset part m)
  | @next part parts n ns proof _ _ _ tail ih =>
    have ne : parts ≠ [] := by cases tail <;> simp
    rw [List.intercalate_cons_of_ne_nil ne]
    exact fun _ h => List.mem_append_right _ (ih h)

private theorem classify_subset {body : Cells} (ok : classify body = some (.logic l)) :
    l.goal ++ l.tactics ⊆ body := by
  unfold classify at ok
  obtain ⟨⟨rev,suffix⟩,found,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨k,args⟩,hit,ok⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only at ok
  split at ok <;> try contradiction
  · cases ok
  · split at ok <;> cases ok
  obtain ⟨⟨deps,script⟩,parsed,ok⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only at ok
  split at ok <;> try contradiction
  cases ok
  have scriptIn := script_subset (uses_iff.mp parsed)
  rw [List.intercalate_splitOn] at scriptIn
  have eq : strip body = rev.reverse ++ suffix := (findRule_span found).1
  intro c mem
  apply strip_subset body
  rw [eq]
  rcases List.mem_append.mp mem with h | h
  · exact List.mem_append_left _ (List.mem_reverse.mpr (strip_subset rev (List.mem_reverse.mp h)))
  · exact List.mem_append_right _ (args_subset hit (scriptIn h))

/-- Both copied portions of the logic job originate in the declaration. -/
theorem logic_subset (parsed : read d.line = some d) (rule : d.rule = .logic l) :
    l.goal ++ l.tactics ⊆ d.line := by
  obtain ⟨_,_,_,body,hd,kind⟩ := read_exact parsed
  rw [rule] at kind
  split at kind
  · cases kind
  obtain ⟨_,_,lead,gap,eq⟩ := name_span hd
  have line := line_split d
  rw [eq] at line
  intro c h
  rw [←line]
  exact List.mem_append_right _ (List.mem_append_right _ (.tail _ (classify_subset kind h)))

private theorem payload_chars (parsed : read d.line = some d) (rule : d.rule = .logic l)
    (clean : ∀ c ∈ d.line, c ≠ 0 ∧ c ≠ 10 ∧ c ≤ 127)
    (premises : ∀ g ∈ gs, ∀ c ∈ g, 1 ≤ c ∧ c ≤ 127) :
    ∀ c ∈ l.payload gs, 1 ≤ c ∧ c ≤ 127 := by
  have copied : ∀ c ∈ l.goal ++ l.tactics, 1 ≤ c ∧ c ≤ 127 := by
    intro c h
    have := clean c (logic_subset parsed rule h)
    omega
  obtain ⟨goal,tactics⟩ := List.forall_mem_append.mp copied
  rw [Logic.payload, Logic.statement, Logic.script, List.forall_mem_append,
    List.forall_mem_append, List.forall_mem_cons, List.forall_mem_append]
  refine ⟨⟨?_,goal⟩,by decide,?_,tactics⟩
  · intro c h
    obtain ⟨g,mem,h⟩ := List.mem_flatMap.mp h
    exact List.forall_mem_cons.mpr ⟨by decide,
      List.forall_mem_append.mpr ⟨premises g mem, by decide⟩⟩ c h
  · intro c h
    obtain ⟨_,_,h⟩ := List.mem_flatMap.mp h
    exact (show ∀ a ∈ ascii "intro;", 1 ≤ a ∧ a ≤ 127 by decide) c h

end Wire

/-- Validate a logic or affine job from one scanned row and its resolved
premise bytes. No `Planned` hypothesis or source-wide invariant is needed. -/
theorem special_valid {x : Bound} (parsed : read x.decl.line = some x.decl)
    (clean : ∀ c ∈ x.decl.line, c ≠ 0 ∧ c ≠ 10 ∧ c ≤ 127)
    (size : x.decl.line.length ≤ 131072)
    (premises : ∀ g ∈ x.premises, ∀ c ∈ g, 1 ≤ c ∧ c ≤ 127)
    (cap : ∀ l, x.decl.rule = .logic l → (l.payload x.premises).length ≤ 262144) :
    ∀ j, x.special = some j → j.valid true = true := by
  intro j hit
  have shorter := name_shorter parsed
  have heading : ([10].intercalate [x.decl.name]).length + 1 ≤ budget true + 1 := by
    simp only [List.intercalate_singleton,budget,ite_true]; omega
  unfold Bound.special at hit
  split at hit <;> try contradiction
  · cases hit
    simp only [Job.valid,Job.heading,List.length_cons,Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨⟨⟨by decide,by decide,by simp,Or.inr rfl,heading,by omega,size⟩,
      Bool.and_eq_true_iff.mpr ⟨Wire.report_name parsed,rfl⟩⟩,List.all_eq_true.mpr ?_⟩
    intro c mem
    have := clean c mem
    exact decide_eq_true (by omega)
  · rename_i l rule
    cases hit
    simp only [Job.valid,Job.heading,List.length_cons,Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨⟨⟨by decide,by decide,by simp,Or.inr rfl,heading,?_,cap l rule⟩,
      Bool.and_eq_true_iff.mpr ⟨Wire.report_name parsed,rfl⟩⟩,List.all_eq_true.mpr ?_⟩
    · simp only [Logic.payload,List.length_append,List.length_cons]; omega
    · exact fun c h => decide_eq_true (Wire.payload_chars parsed rule clean premises c h)

end FormLang.Stage2.ModuleGuest
