import FormLang.Stage2.ModuleGuestLogicScript

/-! Decide the parser's leading `use` step from the same, unsplit bytes
that the guest scans. A successful name ends at the first real semicolon,
and every subsequent command, including an empty one, stays in the suffix. -/
namespace FormLang.Stage2.ModuleGuest.Expansion
open ProofJobs ProofSource

variable {xs tail dep rest script : Cells} {deps : List Cells} {c : Nat}

private theorem no_sep (p : Nat → Bool) (stop : p 59 = false) (xs : Cells) :
    59 ∉ xs.takeWhile p := by
  intro mem
  have test : p 59 = true := List.all_eq_true.mp List.all_takeWhile _ mem
  simp [stop] at test

/-- Neither the name nor the two whitespace runs around it can hide a `;`. -/
private theorem name_split (ok : readName xs 59 = some (dep,rest)) :
    ∃ part, xs.splitOn 59 = part :: rest.splitOn 59 ∧
      readName (part ++ [59]) 59 = some (dep,[]) := by
  have cut : ∃ part, xs = part ++ 59 :: rest ∧ 59 ∉ part := by
    unfold readName at ok
    dsimp only at ok
    split at ok <;> try contradiction
    rename_i punct ys found
    split at ok <;> try contradiction
    rename_i good
    obtain ⟨_, rfl⟩ := good
    cases ok
    refine ⟨xs.takeWhile space ++ (strip xs).takeWhile identChar ++
      ((strip xs).dropWhile identChar).takeWhile space, ?_, ?_⟩
    · rw [List.append_assoc,List.append_assoc,←found]
      simp only [strip,List.takeWhile_append_dropWhile]
    · simp only [List.mem_append,not_or]
      exact ⟨⟨no_sep space rfl _,no_sep identChar rfl _⟩,no_sep space rfl _⟩
  obtain ⟨part,eq,clean⟩ := cut
  rw [eq] at ok ⊢
  exact ⟨part,List.splitOn_append_cons_self_of_not_mem clean _,(readName_sep_iff _).mp ok⟩

/-- Stripping the slice changes only the first part of the split script. -/
private theorem strip_parts (xs : Cells) :
    ∃ part parts, xs.splitOn 59 = part :: parts ∧ (strip xs).splitOn 59 = strip part :: parts := by
  induction xs with
  | nil => exact ⟨[],[],rfl,rfl⟩
  | cons c cs ih =>
    by_cases sep : c = 59
    · subst c
      exact ⟨[],cs.splitOn 59,rfl,rfl⟩
    obtain ⟨part,parts,eq,tail⟩ := ih
    have split : (c :: cs).splitOn 59 = (c :: part) :: parts := by
      simp [List.splitOn_cons_eq_ite_modifyHead,sep,eq]
    refine ⟨c :: part,parts,split,?_⟩
    by_cases small : c ≤ 32
    · simpa [strip,space,small] using tail
    · simpa [strip,space,small] using split

/-- The `use` prefix is wholly within the first part, even if the command
has no semicolon. Only a successful name scan identifies a recursive suffix. -/
private theorem use_parts {part : Cells} {parts : List Cells}
    (eq : strip xs = 117 :: 115 :: 101 :: c :: tail) (small : c ≤ 32)
    (head : (strip xs).splitOn 59 = strip part :: parts) :
    HasUse (strip part) ∧ ∀ {dep rest}, readName (c :: tail) 59 = some (dep,rest) →
      readName ((strip part).drop 3 ++ [59]) 59 = some (dep,[]) ∧ parts = rest.splitOn 59 := by
  obtain ⟨p,ps,split⟩ := List.exists_cons_of_ne_nil (List.splitOn_ne_nil 59 tail)
  have ne : c ≠ 59 := by omega
  rw [eq] at head
  simp [List.splitOn_cons_eq_ite_modifyHead,ne,split] at head
  refine ⟨⟨c,p,head.1.symm,small⟩,?_⟩
  intro dep rest ok
  obtain ⟨front,name,isolated⟩ := name_split ok
  simp [List.splitOn_cons_eq_ite_modifyHead,ne,split] at name
  rw [←head.1,←head.2,name.2]
  rw [←name.1] at isolated
  exact ⟨isolated,rfl⟩

/-- One dependency consumes its own semicolon and recurses on exactly the
unconsumed slice. No success assumption on either parser is needed. -/
theorem readUses_use_iff (eq : strip xs = 117 :: 115 :: 101 :: c :: tail) (small : c ≤ 32) :
    readUses (xs.splitOn 59) = some (deps,script) ↔
      ∃ dep rest more, readName (c :: tail) 59 = some (dep,rest) ∧
        readUses (rest.splitOn 59) = some (more,script) ∧ deps = dep :: more := by
  obtain ⟨part,parts,split,head⟩ := strip_parts xs
  obtain ⟨hit,align⟩ := use_parts eq small head
  obtain ⟨key,len⟩ := use_iff.mp hit
  rw [split,uses_iff]
  constructor
  · intro ok
    cases ok with
    | done _ miss => exact (miss ⟨key,len⟩).elim
    | @next _ _ n ns _ _ _ scan more =>
      have ne : parts ≠ [] := by cases more <;> simp
      obtain ⟨a,as,h,_,raw⟩ := use_command key len scan ne
      rw [←split,join,List.intercalate_splitOn,eq] at h
      cases h
      refine ⟨n,join parts,ns,raw,?_,rfl⟩
      rw [←(align raw).2]
      exact uses_iff.mpr more
  · rintro ⟨dep,rest,more,raw,parsed,rfl⟩
    obtain ⟨scan,remaining⟩ := align raw
    rw [remaining]
    exact .next key len scan (uses_iff.mp parsed)

/-- Keep all semicolons starting at the first non-use command. -/
theorem readUses_no_use (ne : strip xs ≠ []) (miss : ¬HasUse (strip xs)) :
    readUses (xs.splitOn 59) = some ([],strip xs) := by
  obtain ⟨part,parts,split,head⟩ := strip_parts xs
  have joined : strip xs = join (strip part :: parts) := by
    rw [←head,join,List.intercalate_splitOn]
  rw [split,joined,uses_iff]
  apply Uses.done
  · intro empty
    simp only [Bool.and_eq_true,List.isEmpty_iff] at empty
    apply ne
    rw [joined,empty.1,empty.2]; rfl
  · intro hit
    obtain ⟨c,rest,eq,small⟩ := use_iff.mpr hit
    apply miss
    rw [joined,eq]
    cases parts with
    | nil => exact ⟨c,rest,by simp [join],small⟩
    | cons p ps =>
      refine ⟨c,rest ++ 59 :: join (p :: ps),?_,small⟩
      rw [join,List.intercalate_cons_of_ne_nil (by simp),List.append_assoc]; rfl

/-- An empty or whitespace-only suffix does not provide a final tactic. -/
theorem readUses_empty (eq : strip xs = []) : readUses (xs.splitOn 59) = none := by
  obtain ⟨part,parts,split,head⟩ := strip_parts xs
  rw [eq,List.splitOn_nil] at head
  obtain ⟨first,last⟩ := List.cons.inj head
  rw [split,readUses]
  simp [←first,←last]

end FormLang.Stage2.ModuleGuest.Expansion
