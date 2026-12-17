import FormLang.Architecture.ServiceResidentReclaimPath
import FormLang.Architecture.ServiceResidentReclaimRetain
import FormLang.Architecture.ServiceResidentReclaimCuts

namespace FormLang.Architecture.ServiceResidentWitnessElf.Reclaim
open Backend.X64
open Dispatch.Low (Hit Stable touch)
open Gate (S)
open Packet (Code)
open ServiceResidentReset (address Stack Warm Written Scan Ready AtRet Clean)

/-- Lift a wrapper phase, retaining the original frame even at a final CALL. -/
theorem Trail.path {x : XSt} {s t n} (a : Trail n s t) (st : Stack s.cpu)
    (eq : s.cpu.r RSP = x.r RSP) (base : Frame x s.cpu) : Path x n s t := by
  induction n generalizing t with
  | zero => exact ⟨a, base⟩
  | succ n ih =>
    obtain ⟨u, pre, last⟩ := a.cut (Nat.le_succ n)
    rw [show n + 1 - n = 1 by omega] at last
    obtain ⟨ok, v, hv, endEq⟩ := last
    have outside : ¬ (0x1006c0 ≤ u.pc ∧ u.pc < 0x100724) := by
      have := ok.range.1
      omega
    have adv : advance u = some v := by
      rw [advance, ite_eq_right outside, ite_eq_left ok.range, hv]
    have frame {k w} (p : Trail k s w) : Frame x w.cpu := by
      intro addr away
      exact (p.keep st addr (by rw [eq]; exact away)).trans (base addr away)
    have vt : v = t := endEq
    subst v
    exact (ih pre).join (m := 1) ⟨frame pre, Or.inl ok, t, adv, rfl, frame a⟩

#print axioms Trail.path

end FormLang.Architecture.ServiceResidentWitnessElf.Reclaim
