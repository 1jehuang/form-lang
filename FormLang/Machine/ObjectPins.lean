import FormLang.Machine.ObjectPlan
namespace FormLang.Machine.ObjectPins
open Obj ObjectMap ObjectPlan Isa

private theorem unique {α : Type} {f : α → Nat} {l : List α} {a b : α}
    (n : (l.map f).Nodup) (ha : a ∈ l) (hb : b ∈ l) (e : f a = f b) : a = b := by
  induction l with
  | nil => contradiction
  | cons c l ih =>
    simp only [List.map_cons, List.nodup_cons] at n
    rcases List.mem_cons.mp ha with rfl | ma <;> rcases List.mem_cons.mp hb with rfl | hb
    · rfl
    · exact False.elim (n.1 (List.mem_map.mpr ⟨_,hb,e.symm⟩))
    · exact False.elim (n.1 (List.mem_map.mpr ⟨_,ma,e⟩))
    · exact ih n.2 ma hb

variable {v : Array Bool} {ss : List (Nat × Nat)} {r : Nat}

private def writeSlot (v : Array Bool) (a : Array Nat) (s : Nat × Nat) :=
  if v[s.1]?.getD false then a.setIfInBounds s.1 s.2 else a

private theorem fold (v : Array Bool) (i x : Nat) (a : Array Nat) (sz : a.size = 27)
    (n : (ss.map Prod.fst).Nodup) (b : ∀ j y, (j,y) ∈ ss → j < 27) :
    (ss.foldl (writeSlot v) a).size = 27 ∧
    (lookup (ss.foldl (writeSlot v) a) i = x ↔
      ((i,x) ∈ ss ∧ v[i]?.getD false = true) ∨
      ((i ∉ ss.map Prod.fst ∨ v[i]?.getD false ≠ true) ∧ lookup a i = x)) := by
  induction ss generalizing a with
  | nil => simp [sz]
  | cons s ss ih =>
    obtain ⟨j,y⟩ := s
    simp only [List.map_cons,List.nodup_cons] at n
    have h := ih (writeSlot v a (j,y)) (by unfold writeSlot; split <;> simp [sz]) n.2
      (fun k z m => b k z (.tail _ m))
    refine ⟨h.1, h.2.trans ?_⟩
    by_cases eq : j = i
    · subst j
      have absent : (i,x) ∉ ss := fun m => n.1 (List.mem_map.mpr ⟨_,m,rfl⟩)
      have lt := b i y (.head _)
      by_cases seen : v[i]?.getD false = true <;>
        simp [writeSlot,lookup,seen,sz,lt,absent,eq_comm]
      exact fun _ z m => n.1 (List.mem_map.mpr ⟨_,m,rfl⟩)
    · have keep : lookup (writeSlot v a (j,y)) i = lookup a i := by
        unfold writeSlot; split <;> simp [lookup,eq]
      simp [keep,Ne.symm eq]

private theorem spec (p : Pool ss r) (i x : Nat) (hx : x ≠ 16) :
    lookup (pin v ss) i = x ↔ (i,x) ∈ ss ∧ v[i]?.getD false = true := by
  have h := (fold v i x (Array.replicate 27 16) (by simp) p.ids
    (fun j y m => (p.bounds j y m).1)).2
  have d : lookup (Array.replicate 27 16) i = 16 := by
    simp [lookup,Array.getElem?_replicate]; split <;> rfl
  rw [d] at h
  simp only [Ne.symm hx, and_false, or_false] at h
  exact h

private theorem owner (p : Pool ss r) {i : Nat} (u : used (lookup (pin v ss)) i) :
    (i,lookup (pin v ss) i) ∈ ss ∧ v[i]?.getD false = true := by
  simp [used] at u
  exact (spec p i _ (by have := u.1.2; omega)).mp rfl

private theorem valid (p : Pool ss r) : Valid (lookup (pin v ss)) := by
  constructor
  · intro i j ui uj e
    exact congrArg Prod.fst (unique p.regs (owner p ui).1 (owner p uj).1 e)
  · intro i u lt
    exact congrArg Prod.snd (unique p.ids (owner p u).1 (p.args i lt) rfl)

private theorem free_mem {x : Nat} (m : x ∈ vacant v ss) :
    ∃ j, (j,x) ∈ ss ∧ v[j]?.getD false ≠ true := by
  obtain ⟨⟨j,y⟩,h,e⟩ := List.mem_filterMap.mp m
  split at e
  · contradiction
  · cases e; exact ⟨j,h,by assumption⟩

private theorem free_nd (v : Array Bool) (n : (ss.map Prod.snd).Nodup) :
    (vacant v ss).Nodup := by
  induction ss with
  | nil => simp [vacant]
  | cons s ss ih =>
    simp only [List.map_cons,List.nodup_cons] at n
    have no : s.2 ∉ vacant v ss := by
      intro m
      obtain ⟨j,h,_⟩ := free_mem m
      exact n.1 (List.mem_map.mpr ⟨_,h,rfl⟩)
    have tail := ih n.2
    unfold vacant at *
    rw [List.filterMap_cons]
    by_cases h : v[s.1]?.getD false = true
    · rw [ite_eq_left h]; exact tail
    · rw [ite_eq_right h]; exact List.nodup_cons.mpr ⟨no,tail⟩

theorem initial {v : Array Bool} {ss : List (Nat × Nat)} {r : Nat} (p : Pool ss r) : Pins v ss := by
  have fixed : ∀ i x, (i,x) ∈ ss → v[i]?.getD false = true →
      used (lookup (pin v ss)) i ∧ lookup (pin v ss) i = x := by
    intro i x m t
    obtain ⟨lt,le,ne⟩ := p.bounds i x m
    have e := (spec (v := v) p i x (by omega)).mpr ⟨m,t⟩
    exact ⟨by simp [used,e,lt,le,ne],e⟩
  refine ⟨⟨?_,valid p,?_,?_,free_nd v p.regs,?_⟩,?_,fixed⟩
  · exact (fold v 0 0 (Array.replicate 27 16) (by simp) p.ids
      (fun j y m => (p.bounds j y m).1)).1
  · intro i m
    simp [pending] at m
    refine ⟨?_,m.1,m.2.2⟩
    apply Nat.le_of_not_gt
    intro h
    have u := (fixed i _ (p.args i (by omega)) m.2.1).1
    simp [used,m.2.2] at u
  · exact List.Pairwise.filter _ List.nodup_range
  · intro x m
    obtain ⟨j,h,t⟩ := free_mem m
    obtain ⟨_,le,ne⟩ := p.bounds j x h
    refine ⟨le,ne,?_⟩
    intro i u e
    obtain ⟨a,b⟩ := owner p u
    have eq : i = j := congrArg Prod.fst (unique p.regs a h e)
    exact t (eq ▸ b)
  · intro i lt t
    by_cases e : lookup (pin v ss) i = 16
    · right; simp [pending,lt,t,e]
    · exact .inl (fixed i _ (((spec (v := v) p i _ e).mp rfl).1) t).1

end FormLang.Machine.ObjectPins
