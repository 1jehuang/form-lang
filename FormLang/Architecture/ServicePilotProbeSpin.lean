import FormLang.Architecture.ServicePilotProbePoint
import FormLang.Architecture.ServicePilotCommitBytes
import FormLang.Backend.X64GuestFetch

/-! Finite delays at the timer probe. Fetch is a prefix-local query on the
current state. No interrupt delivery or eventual progress is assumed. -/
namespace FormLang.Architecture.ServicePilotProbeSpin
open Backend.X64
open ServicePilotProbePoint (Point pc)
open ServicePilotProbeBytes (window)
open ServicePilotCommitBytes (sext8)

def shortJump (y : XSt) (a : Nat) : Option Int :=
  match window y a 2 with
  | [some op, some d] => if op = 0xeb then some (sext8 d) else none
  | _ => none

theorem decode {ram x credit u y} (p : Point ram x 32 credit u y) :
    window y (pc 32) 2 = [some 0xeb, some 0xfe] ∧ shortJump y (pc 32) = some (-2) := by
  have h : window y (pc 32) 2 = [some 0xeb, some 0xfe] := p.terminal
  refine ⟨h, ?_⟩
  unfold shortJump
  rw [h]
  rfl

inductive Trace (a : Nat) (y : XSt) : Nat → XSt → Nat → Prop where
  | zero : Trace a y a y 0
  | step {b z n d} {c : Nat} (prior : Trace a y b z n) (fetch : shortJump z b = some d)
      (next : Guest.Fetch.byteNext ((b : Int) + 2) z (.jmp d) = some (c : Int)) :
      Trace a y c (exec1 (.jmp d) z) (n + 1)

theorem spin {ram x credit u y} (p : Point ram x 32 credit u y) (n : Nat) :
    Trace (pc 32) y (pc 32) y n := by
  induction n with
  | zero => exact .zero
  | succ _ ih => exact .step ih (decode p).2 rfl

theorem stationary {ram x credit u y a z n} (p : Point ram x 32 credit u y)
    (t : Trace (pc 32) y a z n) : a = pc 32 ∧ z = y := by
  induction t with
  | zero => exact ⟨rfl, rfl⟩
  | step _ fetch next ih =>
    obtain ⟨rfl, rfl⟩ := ih
    rw [(decode p).2] at fetch
    cases fetch
    simp only [Guest.Fetch.byteNext, Option.some.injEq] at next
    exact ⟨by omega, rfl⟩

#print axioms decode
#print axioms spin
#print axioms stationary
end FormLang.Architecture.ServicePilotProbeSpin
