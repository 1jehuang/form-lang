import FormLang.Machine.ExecLink

namespace FormLang.Machine.ExecGlobals
open ExecLink Proc

variable {f : File} {k : Image}
  (m : machine f k = true)
  (d : ExecData.find (ExecFile.ro f) (ExecFile.space f)
    (k.modules.map ExecSource.UnitInfo.m) k.symbols = .ok k.globals)

include m in
private theorem layout : k.plan.layout.globals = k.globals ++ k.links := by
  simp only [machine, Bool.and_eq_true, beq_iff_eq] at m
  exact m.1.1.1.2

include m in
theorem lookup {name : String} {a : Nat} (h : k.globals.lookup name = some a) :
    k.plan.layout.globals.lookup name = some a := by
  simp [layout m, List.lookup_append, h]

include m d in
theorem loaded (before : Nat → Nat) (u : ExecSource.UnitInfo) (hu : u ∈ k.modules) :
    (∀ name b, (name,b) ∈ u.m.strings → ∃ a, ExecNames.resolve k.symbols name = some a ∧
      k.plan.layout.globals.lookup name = some a ∧
      ∀ i : Nat, i ≤ b.size → ExecFile.load f before (a+i) =
        (if h : i < b.size then b[i].toNat else 0) ∧
        a+i < (ExecFile.writable f).base ∧ (ExecFile.constants f).flags = 4) ∧
    (∀ name n, (name,n) ∈ u.m.spaces → ∃ a, ExecNames.resolve k.symbols name = some a ∧
      k.plan.layout.globals.lookup name = some a ∧ 0 < n ∧
      ∀ i : Nat, i < n → ExecFile.load f before (a+i) = 0 ∧ a % 4096 = 0 ∧
        (ExecFile.writable f).flags = 6 ∧ (ExecFile.text f).stop ≤ a+i ∧
        (ExecFile.writable f).base ≤ a+i ∧ a+i < (ExecFile.writable f).stop) := by
  have ok := ExecData.find_ok _ _ _ _ d
  have mem : u.m ∈ k.modules.map ExecSource.UnitInfo.m := List.mem_map_of_mem hu
  constructor
  · intro name b hb
    obtain ⟨a,r,g,p⟩ := ok.1 _ mem name b hb
    refine ⟨a,r,lookup m g,?_⟩
    intro i hi
    have e := ExecFile.ro_sound p before (i := i) (by simp; omega)
    by_cases h : i < b.size <;> simpa [Array.getElem_push,h] using e
  · intro name n hn
    obtain ⟨a,r,g,pos,p⟩ := ok.2.1 _ mem name n hn
    exact ⟨a,r,lookup m g,pos,fun _ hi => ExecFile.space_sound p before hi⟩

private theorem mapped {xs : List String} {ys : Names} {fn : String → Except String (String × Nat)}
    (h : xs.mapM fn = .ok ys) {y} (hy : y ∈ ys) : ∃ x ∈ xs, fn x = .ok y := by
  induction xs generalizing ys with
  | nil => cases h; contradiction
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    cases hx : fn x <;> rw [hx] at h <;> try contradiction
    cases ht : xs.mapM fn <;> rw [ht] at h <;> try contradiction
    cases h
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨x,by simp,hx⟩
    · obtain ⟨z,hz,e⟩ := ih ht hy
      exact ⟨z,List.mem_cons_of_mem _ hz,e⟩

include m d in
theorem origin (l : callbacks k.modules k.symbols k.globals = .ok k.links)
    {name : String} {a : Nat} (h : (name,a) ∈ k.plan.layout.globals) :
    (∃ u ∈ k.modules, (∃ b, (name,b) ∈ u.m.strings) ∨ (∃ n, (name,n) ∈ u.m.spaces)) ∨
    (k.globals.lookup name = none ∧ ExecNames.resolve k.symbols name = some a ∧
      ∃ fn ∈ functions k.modules, ∃ dst, Line.addr dst name ∈ fn.body) := by
  rw [layout m] at h
  rcases List.mem_append.mp h with hg | hl
  · obtain ⟨mod,hm,e⟩ := (ExecData.find_ok _ _ _ _ d).2.2.1 name a hg
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hm
    exact .inl ⟨u,hu,e⟩
  right
  unfold callbacks at l
  obtain ⟨x,hx,e⟩ := mapped l hl
  split at e <;> try contradiction
  rename_i p hp
  cases e
  obtain ⟨ha,hn⟩ := List.mem_filter.mp hx
  refine ⟨by simpa using hn,hp,?_⟩
  obtain ⟨fn,hf,hm⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp ha)
  obtain ⟨line,hi,eq⟩ := List.mem_filterMap.mp hm
  refine ⟨fn,hf,?_⟩
  cases line <;> simp at eq
  subst_vars
  exact ⟨_,hi⟩

end FormLang.Machine.ExecGlobals
