import FormLang.Architecture.ServiceResidentAdvanceContinue

namespace FormLang.Architecture.ServiceResidentWitnessElf.Advance
open Backend.X64
open ServicePilotLiveDecode (bytes)
open ServicePilotWirePoll (Status)
open ServiceResidentWipe
open Sys.KResident (Entry)
open Packet (Code)
open Sys.KReady.Progress (Call Invocation maskFlag Fragment Round)
open Sys.Kernel (CUR)
variable {ram f nonce st d j ops x e a v bank fs t n z}
variable {origin : XSt} {c : Call} {gs : List Entry} {y : XSt}

/-- Exterior word memory is preserved even at the selector's final flag write. -/
theorem Passage.exterior (q : Passage origin x e c gs z y) {i s}
    (h : run i (start z) = some s) :
    ∀ p, ¬ Scheduler.Private p → ¬ Scheduler.GP p →
      s.cpu.m.mem p = (Echo.machine z).m.mem p := by
  intro p off outside
  have cut := q.cut i
  have le := cut.1.mp (by simp only [h, ne_eq, reduceCtorEq, not_false_eq_true])
  rcases Nat.lt_or_eq_of_le le with lt | eq
  · apply ((cut.2.2 s h).2 lt).1 p off
    intro hp
    apply outside
    rw [hp]
    unfold Scheduler.GP
    decide
  · subst i
    rw [Option.some.inj (h.symm.trans q.route.path), cpu]
    exact q.frame.keep p outside off

#print axioms Passage.exterior

end FormLang.Architecture.ServiceResidentWitnessElf.Advance
