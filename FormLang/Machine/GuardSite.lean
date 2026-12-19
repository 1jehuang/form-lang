import FormLang.Machine.Guard
import FormLang.Machine.Ordinary

namespace FormLang.Machine.GuardSite
open Proc GateOrigins Spine Supervisor

set_option linter.unusedVariables false in
theorem site {i : Inputs} {f : File} {k : Kernel.Image} {sz : Sizes} {top : Nat}
    {x : Out} {d : Site} (h : Kernel.Admitted i f k) (sizes : Sized k sz) (sm : Ceiling top)
    (loc : At k sz top x (.site d)) (ok : Allowed f top x.frame d.stmt)
    (guarded : Guard.Protect x (.site d)) (e : Sample) (b : Ports.Bank) :
    Guard.Keep x.frame.mem (Guard.mem (sourceAt k e b x (.site d)).next) := by
  cases ev : Observable.eval d x with
  | none => simp only [sourceAt, ev, Guard.mem]; exact Guard.self _
  | some y =>
    simp only [sourceAt, ev, Guard.mem]
    intro a ha
    have low : a.toNat < floor := by unfold Guard.desc at ha; unfold floor; omega
    have fit := sizes d loc.valid
    unfold Observable.eval at ev
    by_cases body : BodyGuard.Body d.stmt
    · have act : Active k sz top x.frame d.owner := by
        have fr := loc.frame
        cases c : d.stmt <;> simp only [FrameAt, c, BodyGuard.Body] at fr body <;>
          first | exact fr | contradiction
      exact Footprint.stable ev body fit act.1.2.1 a (.inl (Nat.lt_of_lt_of_le low act.1.1)) (guarded a ha)
    cases c : d.stmt <;> simp only [c, BodyGuard.Body] at body <;> try exact (body trivial).elim
    case enter =>
      simp [c, SlotFit.bounded] at fit
      obtain ⟨cap,rfl,le,_⟩ := fit
      simp only [c, Allowed] at ok
      rw [c] at ev
      obtain ⟨bp,sp,m⟩ := PushGuard.entry ev le cap (by omega)
      exact m a (.inl (by omega))
    case call =>
      simp only [c, Allowed] at ok
      simp only [c, Stmt.eval, Option.some.injEq] at ev
      subst y
      have sub : (x.frame.sp-8).toNat = x.frame.sp.toNat - 8 :=
        UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (show 8 ≤ x.frame.sp.toNat by omega))
      apply write_away
      intro j hj eq
      change j < 8 at hj
      subst a
      rw [UInt64.toNat_add, UInt64.toNat_ofNat'] at low
      have bound := x.frame.sp.toNat_lt
      omega
    case leave =>
      simp only [c, Stmt.eval, Option.some.injEq] at ev
      subst y
      rfl

end FormLang.Machine.GuardSite
