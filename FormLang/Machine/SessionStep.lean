import FormLang.Machine.Reenter

namespace FormLang.Machine.Session
open Proc Spine Supervisor
variable {i : Inputs} {f : File} {k : Kernel.Image} {sz : Sizes} {top : Nat}
    {x : Out} {p : Native} {before : BootPages.RAM} {s : State Out} {t : State Native}

theorem protected_step (h : Kernel.Admitted i f k) (sizes : Sized k sz)
    (sm : Ceiling top) (link : Match f k sz top x p) (ok : Defined f k top x)
    (g : Guard.Here k x) (e : Sample) (b : Ports.Bank) :
    Guard.Keep x.frame.mem (Guard.mem (source k e b x).next) := by
  obtain ⟨r,loc⟩ := link.here
  have hit := select h loc
  simp only [source,hit]
  simp only [Defined,Guard.Here,hit] at ok g
  cases r with
  | site d => exact GuardSite.site h sizes sm loc ok g e b
  | port o => exact GuardPorts.port ok g e b
  | startReturn => exact Guard.self _
  | trapReturn => exact GuardPorts.trap loc.frame e b

theorem interior (h : Kernel.Admitted i f k) (sizes : Sized k sz)
    (link : Link f k sz before s t) (a : s.out.next = .inside x) (c : t.out.next = .inside p)
    (agree : Match f k sz s.top x p) (e : Input) (ok : Allowed f k s e) :
    ∃ t', perform f k e t = some t' ∧ Link f k sz before (advance k e s) t' := by
  simp only [Allowed,a] at ok
  simp only [perform,advance,a,c,← link.pair.state,← link.saved]
  have gate := link.gates
  rw [a] at gate
  exact ⟨_,rfl,link.ceiling,link.top,rfl,step h sizes link.ceiling agree ok.1 _ _ _,
    gate.trans (protected_step h sizes link.ceiling agree ok.1 ok.2 _ _)⟩

theorem Link.quiet (h : Link f k sz before s t) :
    Link f k sz before (quiet s) (quiet t) :=
  ⟨h.ceiling,h.top,h.saved,⟨h.pair.next,h.pair.state,rfl⟩,h.gates⟩

theorem step (h : Kernel.Admitted i f k) (sizes : Sized k sz)
    (link : Link f k sz before s t) (e : Input) (ok : Allowed f k s e) :
    ∃ t', perform f k e t = some t' ∧ Link f k sz before (advance k e s) t' := by
  have rel := link.pair.next
  cases a : s.out.next <;> cases c : t.out.next <;> rw [a,c] at rel
  all_goals cases rel
  · exact interior h sizes link a c (by assumption) e ok
  · rename_i stop m valid intact
    simp only [Allowed,a] at ok
    simp only [perform,advance,c,a,← link.pair.state]
    have gate := link.gates
    rw [a] at gate
    cases stop <;> try exact ⟨_,rfl,link.quiet⟩
    rename_i u
    dsimp only at ok ⊢
    cases hu : e.user u m s.out.bank with
    | none => exact ⟨_,rfl,link.quiet⟩
    | some r => exact Reenter.deliver_ok h sz r _ gate intact (ok r hu)

end FormLang.Machine.Session
