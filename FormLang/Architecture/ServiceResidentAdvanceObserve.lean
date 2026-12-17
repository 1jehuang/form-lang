import FormLang.Architecture.ServiceResidentAdvanceRelate
import FormLang.Architecture.ServiceResidentAdvanceExecute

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
variable {u w : Status} {k : Nat} {b : Phase}
variable {r : Visit ram origin f nonce st d j ops x e c gs a v bank fs t n z}

/-- Final observations of the fixed 64-bit resident projection characterize cycles. -/
theorem Visit.observed (r : Visit ram origin f nonce st d j ops x e c gs a v bank fs t n z)
    (ie : Bool) (irq : Mask.Supply) :
    Cycle r u w k b ↔ drive origin ie u w irq k (beginAt v a.first (Echo.cursor a) a.out) = some b ∧ Final b := by
  refine ⟨fun h => h.execute ie irq, ?_⟩
  rintro ⟨seen, done⟩
  obtain ⟨m, p, cycle⟩ := r.total u w
  obtain ⟨run, stop⟩ := cycle.execute ie irq
  have hm := (exact_time seen done m).2.1.mp ⟨p, run, stop⟩
  subst m
  have hp := Option.some.inj (run.symm.trans seen)
  subst p
  exact cycle

#print axioms Visit.observed

end FormLang.Architecture.ServiceResidentWitnessElf.Advance
