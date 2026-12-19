import FormLang.Machine.Spine

namespace FormLang.Machine.SpineResume
open Proc Spine GateOrigins
variable {i : Inputs} {f : File} {k : Kernel.Image} {sz : Sizes} {top : Nat}
  {s : Site} {x y : Out}

private theorem bootLive (h : Kernel.Admitted i f k) {p : Nat × CPU}
    (lo : p.1 ≤ 0x1004bd) : PrefixSites.Live k p := by
  constructor
  · intro c mc _ _ _ e
    have base : 0x1004bd < k.raw.base := by unfold Raw.base; split <;> decide
    have bound := (range_of_chain h.translated mc).1
    omega
  · intro e
    have bound : 0x1004bd < PrefixSites.pc k := by
      unfold PrefixSites.pc
      cases k.raw with | mk b => cases b <;> decide
    omega

theorem resume (h : Kernel.Admitted i f k) {q : Nat} {p : Nat × CPU}
    (u : Back k sz top y.frame.mem y.frame.bp y.frame.sp y.pc q)
    (matchpc : p.1 = y.pc)
    (out : (∃ w, y.outputs = [(.ax,w)]) ∨ (∃ o : Primitives.Op, o.present k.raw ∧
      o.pc k.raw = q ∧ Ports.returns o = false)) :
    (∃ a, At k sz top y a) ∧ PrefixSites.Live k p := by
  generalize eb : y.frame.bp = bp, es : y.frame.sp = sp, ep : y.pc = pc at u
  cases u with
  | start => exact ⟨⟨.startReturn,trivial,ep,trivial,es⟩,bootLive h (by omega)⟩
  | trap => exact ⟨⟨.trapReturn,trivial,ep,trivial,es⟩,bootLive h (by omega)⟩
  | @call s q vs bp sp prior ms call lay origin back =>
    have ev : ∃ z, s.stmt.eval s.fall y.frame (Observable.regs y) = some z := by
      rw [call]; exact ⟨_,rfl⟩
    obtain ⟨z,ev⟩ := ev
    have post := Edges.closed h.edges ms ev
    simp only [Edges.Post,call] at post
    obtain ⟨t,mt,owner,next,ne,_⟩ := post.2.2.2
    refine ⟨⟨.site t,mt,ep.trans next.symm,?_,?_⟩,
      PrefixSites.resumed h.toCertified h.windows ms call (matchpc.trans ep)⟩
    · change Observable.Visible t y
      intro r hr
      cases st : t.stmt <;> simp [Observable.needs,st] at hr
      · exact (ne _ _ st).elim
      · subst r
        rcases out with ⟨w,hw⟩ | ⟨o,mo,eq,no⟩
        · exact ⟨w,by rw [hw]; rfl⟩
        · rw [← eq] at call
          have yes := ReturnIface.captured h.returns ms mt mo call next st
          simp [no] at yes
    · have act : Active k sz top y.frame t.owner := by
        unfold Active
        rw [owner,eb,es]
        exact ⟨lay,prior,origin,back⟩
      simp only [FrameAt]
      exact act

end FormLang.Machine.SpineResume
