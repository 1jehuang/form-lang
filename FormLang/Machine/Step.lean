import FormLang.Machine.PortReturn
import FormLang.Machine.ExitCorrespondence
import FormLang.Machine.IdleCorrespondence

namespace FormLang.Machine.Supervisor
open Proc GateOrigins Spine
variable {i : Inputs} {f : File} {k : Kernel.Image} {sz : Sizes} {top : Nat}
    {o : Primitives.Op} {x : Out} {p : Native}

theorem port_step (h : Kernel.Admitted i f k) (sm : Ceiling top)
    (link : Match f k sz top x p) (loc : At k sz top x (.port o))
    (ok : AllowedPort f top x o) (s : TrapReturn.Saved) (e : Sample) (b : Ports.Bank) :
    SameOutput f k sz top (sourceAt k e b x (.port o)) (targetAt f k s e b p (.port o)) := by
  have pc : p.1 = o.pc k.raw := link.agree.1.trans loc.pc
  have eq := PrefixSites.port link.live pc link.agree loc.visible b e.device
  simp only [sourceAt,targetAt,eq]
  cases ac : (Ports.eval b e.device (Ports.canonical x) o).action with
  | ret v =>
    simp only [port,primitive,ac,link.agree.2.1]
    exact ⟨.inside (returning h sm link loc ok e b v rfl ac),rfl,rfl⟩
  | stop =>
    simp only [port,primitive,ac]
    exact ⟨.outside (a := .halt) trivial (updated h sm link loc ok e b).2,rfl,rfl⟩
  | enter a =>
    simp only [port,primitive,ac]
    obtain ⟨rfl,rfl⟩ := ReturnIface.enter_spec ac
    exact ExitCorrespondence.release _ _ _ _ link.text (TrapFrame.returnAt link.text _ (ok.2.2 rfl))
  | idle =>
    have := ReturnIface.idle_spec ac
    subst o
    have inc : Incoming k sz top p.2.f k.raw.idle := by
      rw [link.agree.2.1]; exact loc.frame
    have room : TimerWake.normal p.2.f.sp := by
      rw [link.agree.2.1]; exact ok.2.1 rfl
    simp only [port,primitive,ac]
    change SameOutput f k sz top (idling k b e x.frame)
      (interrupt k b e {p.2 with f := {p.2.f with mem := x.frame.mem}})
    rw [← link.agree.2.1]
    exact IdleCorrespondence.idle h sm inc room link.intact e b

/-- One arbitrary source step, including control transfers through the
    machine stack and privilege boundary. Determinism is relative to the
    same environment choices. No target-step success premise. -/
theorem step (h : Kernel.Admitted i f k) (sizes : Sized k sz) (sm : Ceiling top)
    (link : Match f k sz top x p) (ok : Defined f k top x)
    (s : TrapReturn.Saved) (e : Sample) (b : Ports.Bank) :
    SameOutput f k sz top (source k e b x) (target f k s e b p) := by
  obtain ⟨r,loc⟩ := link.here
  have hit := select h loc
  simp only [source,target,link.agree.1,hit]
  simp only [Defined,hit] at ok
  cases r with
  | site d => exact ordinary h sizes sm link loc ok s e b
  | port o => exact port_step h sm link loc ok s e b
  | startReturn =>
    simp only [sourceAt,targetAt,link.agree.2.1]
    exact ⟨.outside (a := .halt) trivial link.text,rfl,rfl⟩
  | trapReturn => exact ExitCorrespondence.trap h link loc s e b

end FormLang.Machine.Supervisor
