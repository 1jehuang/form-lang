import FormLang.Machine.Access

namespace FormLang.Machine.RecordChain
open Proc Spine DepthGraph DepthData

private theorem above {i f k} {s : Site} (h : Kernel.Admitted i f k)
    (hs : s ∈ k.sites) : 0x1004bd < s.fall := by
  have base : 0x1004bd < k.raw.base := by unfold Raw.base; split <;> decide
  obtain ⟨lo,lt,_⟩ := range_of_chain h.translated hs
  omega

theorem high {i f k a pc} (h : Kernel.Admitted i f k)
    (hit : marked k a pc = true) : 0x1004bd < pc := by
  simp only [marked, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hit
  obtain ⟨s,hs,⟨rfl,_⟩,_⟩ := hit
  exact above h hs

theorem same {i f k} {s t : Site} (h : Kernel.Admitted i f k)
    (hs : s ∈ k.sites) (ht : t ∈ k.sites) (e : s.fall = t.fall) : s = t := by
  obtain ⟨lo,lt,hi⟩ := range_of_chain h.translated hs
  change s.fall ≤ 0x100000 + BootElf.textSize f at hi
  have p := (range_of_chain h.translated ht).2.1
  obtain ⟨_,_,_,_,one,_⟩ := h.covered (a := s.fall - 1) (by omega) (by omega)
  exact (one s hs (by omega) (by omega)).trans (one t ht (by omega) (by omega)).symm

private theorem splitHead {k m head ret b r} (p : Follows k m head ret b r) :
    (b = head ∧ r = ret) ∨
    (∃ s : Site, s ∈ k.sites ∧ s.fall = ret ∧ Follows k m (prev m head) (cont m head) b r) := by
  induction p with
  | first => exact .inl ⟨rfl,rfl⟩
  | next _ hs st ih =>
    right
    rcases ih with ⟨rfl,e⟩ | ⟨s,mem,e,path⟩
    · exact ⟨_,hs,e,.first⟩
    · exact ⟨s,mem,e,.next path hs st⟩

theorem root {i f k m bp pc} (h : Kernel.Admitted i f k)
    (low : pc ≤ 0x1004bd) : Records k m bp pc := by
  intro s q vs b p hs _
  rcases splitHead p with ⟨_,e⟩ | ⟨t,ht,e,_⟩
  · have := above h hs
    omega
  · have := above h ht
    omega

theorem add {i f k m bp} {s : Site} {q vs} (h : Kernel.Admitted i f k)
    (hs : s ∈ k.sites) (st : s.stmt = .call q vs)
    (one : Values k m bp (kind s.owner) (classify k q))
    (below : Records k m (prev m bp) (cont m bp)) : Records k m bp s.fall := by
  intro t u args b p ht tt
  rcases splitHead p with ⟨rfl,e⟩ | ⟨_,_,_,path⟩
  · cases same h ht hs e
    cases st.symm.trans tt
    exact one
  · exact below t u args b path ht tt

end FormLang.Machine.RecordChain
