import FormLang.Machine.Supervisor
import FormLang.Machine.SpineIdle
import FormLang.Machine.SpineResume

namespace FormLang.Machine.IdleCorrespondence
open Proc GateOrigins Spine Supervisor

variable {i : Inputs} {f : File} {k : Kernel.Image} {sz : Sizes} {top : Nat} {t : CPU}

private theorem returned {x : Out} {p : Native} (h : Kernel.Admitted i f k)
    (back : Back k sz top x.frame.mem x.frame.bp x.frame.sp x.pc k.raw.idle)
    (agree : Agrees p x) (text : PhysicalFetch.intact f x.frame.mem) : Match f k sz top x p := by
  have present : (Primitives.Op.control .idle).present k.raw := by
    simp [Primitives.Op.present, Primitives.ops]
  obtain ⟨here, live⟩ := SpineResume.resume (y := x) (p := p) h back agree.1
    (.inr ⟨.control .idle, present, rfl, rfl⟩)
  exact ⟨agree, here, live, text⟩

theorem idle (h : Kernel.Admitted i f k) (sm : Ceiling top)
    (inc : Incoming k sz top t.f k.raw.idle) (room : TimerWake.normal t.f.sp)
    (init : PhysicalFetch.intact f t.f.mem) (e : Sample) (b : Ports.Bank) :
    SameOutput f k sz top (idling k b e t.f) (interrupt k b e t) := by
  unfold idling interrupt
  cases hw : e.wake with
  | false => exact ⟨.outside trivial init, rfl, rfl⟩
  | true =>
    rw [(TimerWake.wake h.toCertified t.f.mem t.f.sp e.snapshot e.flags room).2.1]
    obtain ⟨same, next, intact⟩ := SpineIdle.keep h sm inc room e.snapshot e.flags
    have rd := same.read sm (Nat.le_refl _) inc.2.1
    refine ⟨.inside (returned h next.2.2 ?_ (intact init)), rfl, rfl⟩
    exact ⟨congrArg UInt64.toNat rd.symm, rfl, by simp [pop, results]⟩

end FormLang.Machine.IdleCorrespondence
