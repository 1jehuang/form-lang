import FormLang.Machine.Sites
import Std.Data.HashSet.Lemmas

namespace FormLang.Machine.Edges
open FormLang.Machine.Proc

private def localKey (cont : Bool) (s : Site) : Option (String × Nat) :=
  match s.stmt with
  | .enter .. => none
  | .capture _ => if cont then some (s.owner,s.pc) else none
  | _ => some (s.owner,s.pc)

private def entry (s : Site) : Option (Nat × Nat) :=
  match s.stmt with
  | .enter n _ => some (s.pc,n)
  | _ => none

private def check (body resume : Std.HashSet (String × Nat))
    (calls : Std.HashSet (Nat × Nat)) (s : Site) : Bool :=
  match s.stmt with
  | .leave _ => true
  | .call q vs => vs.length ≤ 6 && calls.contains (q,vs.length) && resume.contains (s.owner,s.fall)
  | .jump q => body.contains (s.owner,q)
  | .branch _ _ _ q => body.contains (s.owner,q) && body.contains (s.owner,s.fall)
  | _ => body.contains (s.owner,s.fall)

def accept (ss : List Site) (raw : List (Nat × Nat)) : Bool :=
  let body := Std.HashSet.ofList (ss.filterMap (localKey false))
  let resume := Std.HashSet.ofList (ss.filterMap (localKey true))
  let calls := Std.HashSet.ofList (ss.filterMap entry ++ raw)
  ss.all (check body resume calls)

def Within (ss : List Site) (owner : String) (pc : Nat) (cont : Bool) : Prop :=
  ∃ t ∈ ss, t.owner = owner ∧ t.pc = pc ∧
    (∀ n k, t.stmt ≠ .enter n k) ∧ (∀ i, t.stmt = .capture i → cont = true)

def Target (ss : List Site) (raw : List (Nat × Nat)) (pc n : Nat) : Prop :=
  (∃ t ∈ ss, t.pc = pc ∧ ∃ k, t.stmt = .enter n k) ∨ (pc,n) ∈ raw

private theorem within_sound {ss owner pc cont}
    (h : (owner,pc) ∈ List.filterMap (localKey cont) ss) : Within ss owner pc cont := by
  obtain ⟨t,m,e⟩ := List.mem_filterMap.mp h
  refine ⟨t,m,?_⟩
  cases a : t.stmt <;> simp [localKey,a] at e ⊢ <;> try exact e
  exact ⟨e.2.1,e.2.2,e.1⟩

private theorem target_sound {ss raw pc n}
    (h : (pc,n) ∈ List.filterMap entry ss ++ raw) : Target ss raw pc n := by
  rcases List.mem_append.mp h with m|m
  · obtain ⟨t,mt,e⟩ := List.mem_filterMap.mp m
    left
    refine ⟨t,mt,?_⟩
    cases a : t.stmt <;> simp [entry,a] at e ⊢
    exact e
  exact .inr m

def Post (ss : List Site) (raw : List (Nat × Nat)) (s : Site) (pc : Nat) : Prop :=
  match s.stmt with
  | .leave _ => True
  | .call q vs => pc = q ∧ vs.length ≤ 6 ∧ Target ss raw pc vs.length ∧ Within ss s.owner s.fall true
  | _ => Within ss s.owner pc false

theorem closed {ss raw s f r o} (ok : accept ss raw = true) (m : s ∈ ss)
    (ev : s.stmt.eval s.fall f r = some o) : Post ss raw s o.pc := by
  unfold accept at ok
  have h := List.all_eq_true.mp ok s m
  cases a : s.stmt <;>
    simp only [check,a, Bool.and_eq_true, decide_eq_true_eq, Std.HashSet.contains_ofList,
      List.contains_iff_mem, Stmt.eval, Option.map_eq_some_iff, Option.some.injEq, Post] at h ev ⊢
  case binary =>
    obtain ⟨_,_,rfl⟩ := ev
    exact within_sound h
  all_goals subst o
  case branch => split <;> exact within_sound (by first | exact h.1 | exact h.2)
  case call => exact ⟨rfl,h.1.1,target_sound h.1.2,within_sound h.2⟩
  all_goals exact within_sound h

end FormLang.Machine.Edges
