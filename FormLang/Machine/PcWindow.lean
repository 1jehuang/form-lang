import FormLang.Machine.KernelLink
import FormLang.Machine.GateOrigins

namespace FormLang.Machine.PcWindow
open Proc Observable

def NoTarget (ss : List Site) (q : Nat) : Bool :=
  ss.all fun s => match s.stmt with
    | .jump p | .branch _ _ _ p | .call p _ => p != q
    | _ => true

theorem follows {ss : List Site} {s : Site} {x u : Out} (m : s ∈ ss)
    (step : Step s x u) (d : ∀ v, s.stmt ≠ .leave v)
    (n : NoTarget ss u.pc = true) : s.fall = u.pc := by
  have ok := List.all_eq_true.mp n s m
  have ev := step.2.2
  cases a : s.stmt <;>
    simp only [Observable.eval,a,Stmt.eval,Option.map_eq_some_iff,Option.some.injEq] at ev ok
  case leave v => exact (d v a).elim
  case binary => obtain ⟨_,_,rfl⟩ := ev; rfl
  all_goals subst u
  case branch => split <;> simp_all
  all_goals first | rfl | simp at ok

variable {i : Inputs} {f : File} {k : Kernel.Image}

theorem prev (h : Kernel.Certified i f k) {s t : Site} (a : s ∈ k.sites)
    (b : t ∈ k.sites) (e : s.fall = t.fall) : s = t := by
  obtain ⟨lo,lt,hi⟩ := range_of_chain h.translated a
  change s.fall ≤ 0x100000 + BootElf.textSize f at hi
  have p := (range_of_chain h.translated b).2.1
  obtain ⟨z,_,_,_,one,_⟩ := h.covered (a := s.fall - 1) (by omega) (by omega)
  exact (one s a (by omega) (by omega)).trans (one t b (by omega) (by omega)).symm

theorem unique (h : Kernel.Certified i f k) {s t : Site} {x u : Out}
    (a : s ∈ k.sites) (b : t ∈ k.sites) (step : Step s x u)
    (d : ∀ v, s.stmt ≠ .leave v) (n : NoTarget k.sites u.pc = true)
    (e : t.fall = u.pc) : s = t :=
  prev h a b ((follows a step d n).trans e.symm)

end FormLang.Machine.PcWindow
