import FormLang.Machine.LocalRank
import FormLang.Machine.RecordKeep

namespace FormLang.Machine.RankBody
open Proc GateOrigins Spine DepthData DepthGraph StackBound Supervisor LocalRank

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

theorem step {i f k sz top} {x y : Out} {d : Site}
    (h : Kernel.Admitted i f k) (fit : Sized k sz) (sm : Ceiling top)
    (loc : At k sz top x (.site d)) (allow : Spine.Allowed f top x.frame d.stmt)
    (step : Observable.Step d x y) (p : Needs k x.frame (.site d))
    (body : BodyGuard.Body d.stmt) : Here k y := by
  have facts : Suspended k x.frame := by
    cases e : d.stmt <;> simp only [Needs,e,BodyGuard.Body] at p body <;> first | exact p | contradiction
  have old : Active k sz top x.frame d.owner := by
    have fr := loc.frame
    cases e : d.stmt <;> simp only [FrameAt, e, BodyGuard.Body] at fr body <;> first | exact fr | contradiction
  have away : ∀ a : Word, x.frame.bp.toNat ≤ a.toNat → a.toNat < top → Footprint.Away d.stmt x.frame a := by
    intro a l u
    cases e : d.stmt <;> simp only [Allowed, e, BodyGuard.Body] at allow body <;>
      first | contradiction | exact allow a (.inl ⟨l,u⟩)
  have ok := fit d loc.valid
  have ev := step.2.2
  unfold Observable.eval at ev
  obtain ⟨lay, _, _, back⟩ := old
  obtain ⟨_,bp,_⟩ := BodyGuard.frame ev body (safe sm lay.2.2 ok away)
  have same : Same x.frame.bp.toNat top x.frame.mem y.frame.mem := fun a l u =>
    Footprint.stable ev body ok lay.2.1 a (.inr l) (away a l u)
  obtain ⟨prevEq,retEq⟩ := same.saved (bp := x.frame.bp) sm (Nat.le_refl _) lay.2.2
  have kept : Suspended k y.frame := by
    unfold Suspended
    rw [bp,prevEq,retEq]
    refine RecordKeep.keep h fit sm back facts ?_
    intro a l
    have bound := sm.small
    have hi := lay.2.2
    simp only [UInt64.toNat_add, UInt64.toNat_ofNat] at l
    exact same a (by omega)
  have edge : Edges.Within k.sites d.owner y.pc false := by
    have post := Edges.closed (s := d) h.edges loc.valid step.2.2
    cases e : d.stmt <;> simp only [Edges.Post,BodyGuard.Body,e] at post body <;>
      first | exact post | contradiction
  obtain ⟨t,mt,_,pc,ne,_⟩ := edge
  refine LocalRank.here h (r := .site t) mt pc.symm ?_
  cases e : t.stmt <;> simp only [Needs,e] <;> try exact kept
  exact (ne _ _ e).elim

end FormLang.Machine.RankBody
