import FormLang.Stage2.ModuleGuestLayout
import FormLang.Stage2.ProofDriverWire

/-! Source-order prefix accounting. The producer first checks the *old*
line size, then checks the expanded payload. These are different bounds.
Both follow from the public `Planned` predicate. -/
namespace FormLang.Stage2.ModuleGuest
open ProofJobs ProofSource
open ProofDriver (wire wire_cons wire_append wire_nil)

def previous (xs : List Bound) := (xs.map Bound.decl).reverse

def sent (src : Source) (xs : List Bound) :=
  preamble src ++ wire (xs.filterMap Bound.special)

def extra (ds : List Decl) (data : Cells) := if ds = [] then data else 10 :: data

variable {ds : List Decl} {d : Decl} {x : Bound} {j : Job} {src : Source}
  {imp root : Cells} {p : Plan} {xs ys : List Bound}

theorem names_snoc (ds : List Decl) (d : Decl) :
    namesText (ds ++ [d]) = namesText ds ++ extra ds d.name := by
  by_cases empty : ds = []
  · simp [empty,namesText,extra]
  simp only [namesText,List.map_append,extra,ite_eq_right empty]
  rw [join_append (by simp [empty]) (by simp)]; simp

theorem lines_snoc (ds : List Decl) (d : Decl) :
    lines (ds ++ [d]) = lines ds ++ extra ds d.line := by
  by_cases empty : ds = []
  · simp [empty,lines,extra]
  simp only [lines,List.map_append,extra,ite_eq_right empty]
  rw [join_append (by simp [empty]) (by simp)]; simp

theorem previous_snoc (xs : List Bound) (x : Bound) :
    previous (xs ++ [x]) = x.decl :: previous xs := by simp [previous]

theorem sent_append (src : Source) (xs ys : List Bound) :
    sent src (xs ++ ys) = sent src xs ++ wire (ys.filterMap Bound.special) := by
  rw [sent,sent,List.filterMap_append,wire_append,List.append_assoc]

theorem sent_term (term : x.decl.rule = .term) :
    sent src (xs ++ [x]) = sent src xs ∧ terms (xs ++ [x]) = terms xs ++ [x.decl] := by
  simp [sent_append,terms,Bound.special,Bound.term,term]

theorem sent_special (spec : x.special = some j) :
    sent src (xs ++ [x]) = sent src xs ++ wire [j] ∧ terms (xs ++ [x]) = terms xs := by
  have none : x.term = none := by
    unfold Bound.special at spec
    split at spec <;> try contradiction
    all_goals simp [Bound.term, *]
  simp [sent_append,spec,terms,none]

theorem published (p : Plan) :
    p.emit.bytes = sent p.source p.assigned ++ wire (group (terms p.assigned)) := by
  rw [ProofDriver.bytes]
  simp only [Plan.emit,jobs,wire_append,sent,preamble,List.cons_append,List.append_assoc,
    List.nil_append]

theorem record (kind : Nat) (name text : Cells) :
    wire [⟨kind,[name],text⟩] = (kind :: (name ++ [0])) ++ (text ++ [0]) := by
  simp [wire_cons,Job.heading]

theorem group_record (nonempty : ds ≠ []) :
    wire (group ds) = (3 :: (namesText ds ++ [0])) ++ (lines ds ++ [0]) := by
  simp [group,nonempty,wire_cons,Job.heading,namesText,lines]

private theorem headroom_tail (n : Nat) (xs ys : List Bound)
    (ok : headroom n (xs ++ ys) = true) :
    headroom (n + (wire (xs.filterMap Bound.special)).length) ys = true := by
  induction xs generalizing n with
  | nil => simpa using ok
  | cons x xs ih =>
    rw [List.cons_append,headroom] at ok
    rw [List.filterMap_cons]
    cases h : x.special with
    | none => rw [h] at ok; exact ih n ok
    | some j =>
      rw [h] at ok
      have tail := ih _ (Bool.and_eq_true_iff.mp ok).2
      simp only [wire_cons,List.length_append,List.length_cons]
      apply Eq.trans _ tail
      apply congrArg (headroom · ys)
      omega

structure Capacity (src : Source) (xs : List Bound) : Prop where
  out : (sent src xs).length ≤ 1048576
  names : (namesText (terms xs)).length ≤ 786432
  terms : (lines (ProofSource.terms xs)).length ≤ 786432

private theorem scratch (ds : List Decl) (ok : (group ds).all (Job.valid true) = true) :
    (namesText ds).length ≤ 786432 ∧ (lines ds).length ≤ 786432 := by
  by_cases empty : ds = []
  · simp [empty,namesText,lines]
  simp only [group,List.isEmpty_iff,ite_eq_right empty,List.all_cons,Job.valid,budget,
    Bool.and_eq_true,decide_eq_true_eq,Job.heading,List.length_cons,ite_true] at ok
  unfold namesText lines
  omega

theorem capacity (ok : Planned true imp root p) (pos : p.assigned = xs ++ ys) :
    Capacity p.source xs := by
  have valid := ok.valid
  simp only [Module.valid,Bool.and_eq_true,decide_eq_true_eq] at valid
  have total := valid.1.1.1.2.2.1
  rw [published,pos,sent_append,List.length_append,List.length_append] at total
  have jobs : (group (terms p.assigned)).all (Job.valid true) = true := by
    have all := valid.1.2
    rw [Plan.emit,ProofSource.jobs,List.all_append] at all
    exact (Bool.and_eq_true_iff.mp all).2
  obtain ⟨ns,ts⟩ := scratch _ jobs
  have both : terms p.assigned = terms xs ++ terms ys := by simp [terms,pos]
  rw [both,namesText,List.map_append] at ns
  rw [both,lines,List.map_append] at ts
  exact ⟨by omega,Nat.le_trans (join_prefix _ _) ns,Nat.le_trans (join_prefix _ _) ts⟩

/-- All independent information required to consume the next declaration.
No RAM writes or branch outcomes occur in this predicate. -/
structure RowSpec (src : Source) (xs : List Bound) (x : Bound) : Prop where
  parsed : read x.decl.line = some x.decl
  clean : ∀ c ∈ x.decl.line, c ≠ 0 ∧ c ≠ 10 ∧ c ≤ 127
  fresh : x.decl.name ∉ (previous xs).map Decl.name
  heap : nameSize (previous xs) + x.decl.name.length ≤ 786432
  resolved : Resolved (previous xs) x.decl.rule x.premises
  cap : Capacity src (xs ++ [x])
  room : ∀ j, x.special = some j →
    (sent src xs).length + x.decl.line.length + x.decl.name.length + 3 ≤ 1048576
  valid : ∀ j, x.special = some j → j.valid true = true

theorem row_spec (ok : Planned true imp root p) (pos : p.assigned = xs ++ x :: ys)
    (resolve : Resolved (previous xs) x.decl.rule x.premises) : RowSpec p.source xs x := by
  have eq : p.source.decls = xs.map Bound.decl ++ x.decl :: ys.map Bound.decl := by
    rw [←ok.scope.cover,pos,List.map_append,List.map_cons]
  have mem : x.decl ∈ p.source.decls := by rw [eq]; exact List.mem_append_right _ (.head _)
  have fresh := ok.parsed.names
  rw [eq,List.map_append,List.map_cons,List.nodup_append] at fresh
  have size := nameSize_bound ok.parsed
  rw [eq,nameSize_append] at size
  change nameSize (xs.map Bound.decl) + (x.decl.name.length + nameSize (ys.map Bound.decl)) ≤ _ at size
  refine ⟨ok.parsed.declared _ mem,declared_clean ok.parsed mem,?_,?_,resolve,
    capacity ok (ys := ys) (by rw [pos,List.append_assoc]; rfl),?_,?_⟩
  · rw [previous,List.map_reverse,List.mem_reverse]
    exact fun h => fresh.2.2 _ h _ (.head _) rfl
  · rw [previous,nameSize_reverse]; omega
  · intro j hit
    have room := ok.room
    rw [Plan.room,pos] at room
    have current := headroom_tail _ _ _ room
    rw [headroom,hit] at current
    have head := of_decide_eq_true (Bool.and_eq_true_iff.mp current).1
    rw [sent,preamble,List.length_append,List.length_cons,List.length_append,List.length_singleton]
    omega
  · intro j hit
    have valid := ok.valid
    simp only [Module.valid,Bool.and_eq_true] at valid
    apply List.all_eq_true.mp valid.1.2 j
    exact List.mem_append_left _ (List.mem_filterMap.mpr ⟨x,by rw [pos]; simp,hit⟩)

end FormLang.Stage2.ModuleGuest
