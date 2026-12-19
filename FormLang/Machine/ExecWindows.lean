import FormLang.Machine.ExecLink

namespace FormLang.Machine.ExecWindows
open ExecLink Proc

variable {f : File} {k : Image}

def Window (f : File) (k : Image) (p : Nat) (g : ExecLink.Range) : Prop :=
  let n := ((functions k.modules).take g.index).foldl (fun x d => x + (RowOrigin.rows d).length) 0
  g ∈ k.plan.gaps ∧ g.lo ≤ p ∧ p < g.hi ∧
  g.lo = (if n = 0 then (ExecFile.code f).start else (k.sites[n-1]?.map Site.fall).getD 0) ∧
  g.hi = (k.sites[n]?.map Site.pc).getD (ExecFile.code f).limit ∧
  ∀ s ∈ k.sites, s.fall ≤ g.lo ∨ g.hi ≤ s.pc

private theorem window (m : machine f k = true)
    (t : TextCover.accept (ExecFile.code f) k.sites k.ranges = true)
    {g : ExecLink.Range} (h : g ∈ k.plan.gaps) {p} (l : g.lo ≤ p) (u : p < g.hi) :
    Window f k p g ∧ ∃ name, (g.index,name) ∈ insertions k.modules := by
  simp only [machine, Bool.and_eq_true] at m
  have a := List.all_eq_true.mp m.1.2 g h
  simp only [span, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at a
  obtain ⟨⟨x,y⟩,⟨i,name⟩,hm,e⟩ := a
  change i = g.index at e
  subst i
  refine ⟨⟨h,l,u,x,y,fun s hs => ?_⟩,name,hm⟩
  exact (TextCover.site_bounds t hs).2.2.2 (g.lo,g.hi) (List.mem_map.mpr ⟨g,h,rfl⟩)

theorem covered (m : machine f k = true)
    (t : TextCover.accept (ExecFile.code f) k.sites k.ranges = true)
    {p} (l : (ExecFile.code f).start ≤ p) (u : p < (ExecFile.code f).limit) :
    (∃ s ∈ k.sites, s.pc ≤ p ∧ p < s.fall) ∨
    ∃ g, Window f k p g ∧ ∃ name, (g.index,name) ∈ insertions k.modules := by
  obtain ⟨s|r,h,_⟩ := TextCover.covered t l u
  · exact .inl ⟨s,h⟩
  · obtain ⟨hr,a,b⟩ := h
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hr
    exact .inr ⟨g,window m t hg a b⟩

def Label (f : File) (k : Image) (name : String) (p : Nat) : Prop :=
  ExecNames.resolve k.symbols name = some p ∧
  ∃ g, Window f k p g ∧ (g.index,some name) ∈ insertions k.modules

theorem labels (m : machine f k = true)
    (t : TextCover.accept (ExecFile.code f) k.sites k.ranges = true) :
    Label f k "_start" (ExecFile.entry f) ∧
    (∀ name p, (name,p) ∈ k.links → Label f k name p) ∧
    (∀ name a p, (name,a,p) ∈ k.external → a ≤ 6 ∧ Label f k (symbol name a) p) := by
  have mk : ∀ name p, ExecNames.resolve k.symbols name = some p →
      (∃ g ∈ k.plan.gaps, (g.lo ≤ p ∧ p < g.hi) ∧
        (g.index,some name) ∈ insertions k.modules) → Label f k name p := by
    rintro name p e ⟨g,h,⟨l,u⟩,i⟩
    exact ⟨e,g,(window m t h l u).1,i⟩
  simp only [machine, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    ExecLink.Range.contains, decide_eq_true_eq, beq_iff_eq, List.contains_iff_mem] at m
  obtain ⟨⟨⟨⟨⟨e,h⟩,_⟩,links⟩,_⟩,raw⟩ := m
  refine ⟨mk _ _ e h,fun n p hp => ?_,fun n a p hp => ?_⟩
  · have b := links (n,p) hp
    exact mk _ _ b.1 b.2
  · have b := raw (n,a,p) hp
    exact ⟨b.1.1,mk _ _ b.1.2 b.2⟩

end FormLang.Machine.ExecWindows
