import FormLang.Machine.Spine

namespace FormLang.Machine.SpineBody
open Proc Spine GateOrigins

variable {i : Inputs} {f : File} {k : Kernel.Image} {sz : Sizes} {top : Nat} {s : Site} {x y : Out}

private theorem safe {g : Frame} {st : Stmt} {n : Nat} (sm : Ceiling top)
    (hi : g.bp.toNat + 16 ≤ top) (ok : SlotFit.bounded n st = true)
    (away : ∀ a : Word, g.bp.toNat ≤ a.toNat → a.toNat < top → Footprint.Away st g a) :
    BodyGuard.Safe g st := by
  apply Footprint.body_safe ok
  cases st <;> try trivial
  intro e he j hj l hl
  apply away (g.bp + e + UInt64.ofNat j) _ _ l hl
  all_goals
    have bound := sm.small
    rcases he with rfl | rfl <;> simp [UInt64.toNat_add] <;> omega

theorem active (_h : Kernel.Admitted i f k) (sizes : Sized k sz) (sm : Ceiling top)
    (loc : At k sz top x (.site s)) (allow : Allowed f top x.frame s.stmt)
    (step : Observable.Step s x y) (body : BodyGuard.Body s.stmt) : Active k sz top y.frame s.owner := by
  have old : Active k sz top x.frame s.owner := by
    have fr := loc.frame
    cases e : s.stmt <;> simp only [FrameAt, e, BodyGuard.Body] at fr body <;> first | exact fr | contradiction
  have away : ∀ a : Word, x.frame.bp.toNat ≤ a.toNat → a.toNat < top → Footprint.Away s.stmt x.frame a := by
    intro a l u
    cases e : s.stmt <;> simp only [Allowed, e, BodyGuard.Body] at allow body <;>
      first | contradiction | exact allow a (.inl ⟨l,u⟩)
  have ok := sizes s loc.valid
  have ev := step.2.2
  unfold Observable.eval at ev
  obtain ⟨lay, prior, origin, back⟩ := old
  obtain ⟨sp,bp,_⟩ := BodyGuard.frame ev body (safe sm lay.2.2 ok away)
  have same : Same x.frame.bp.toNat top x.frame.mem y.frame.mem := fun a l u =>
    Footprint.stable ev body ok lay.2.1 a (.inr l) (away a l u)
  obtain ⟨p,c⟩ := same.saved (bp := x.frame.bp) sm (Nat.le_refl _) lay.2.2
  unfold Active
  rw [bp,sp,p,c]
  refine ⟨lay,prior,origin,back.keep sm ?_⟩
  intro a l
  have bound := sm.small
  have hi := lay.2.2
  simp only [UInt64.toNat_add, UInt64.toNat_ofNat] at l
  exact same a (by omega)

theorem within (h : Kernel.Admitted i f k) (_sizes : Sized k sz) (_sm : Ceiling top)
    (loc : At k sz top x (.site s)) (_allow : Allowed f top x.frame s.stmt)
    (step : Observable.Step s x y) (act : Active k sz top y.frame s.owner)
    (no : (∀ q vs, s.stmt ≠ .call q vs) ∧ (∀ v, s.stmt ≠ .leave v)) :
    ∃ a, At k sz top y a := by
  have localEdge : Edges.Within k.sites s.owner y.pc false := by
    have post := Edges.closed (s := s) h.edges loc.valid step.2.2
    cases e : s.stmt <;> simp only [Edges.Post,e] at post <;> try exact post
    case call => exact (no.1 _ _ e).elim
    case leave => exact (no.2 _ e).elim
  obtain ⟨t,mt,owner,pc,ne,nc⟩ := localEdge
  refine ⟨.site t,mt,pc.symm,?_,?_⟩
  · have empty : Observable.needs t.stmt = [] := by
      cases e : t.stmt <;> try rfl
      · exact (ne _ _ e).elim
      · cases nc _ e
    simp [Visible,Observable.Visible,empty]
  · cases e : t.stmt <;> simp only [FrameAt,e,owner] <;> try exact act
    exact (ne _ _ e).elim

end FormLang.Machine.SpineBody
