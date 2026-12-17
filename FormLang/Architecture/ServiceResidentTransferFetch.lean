import FormLang.Architecture.ServiceResidentTransferDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Transfer
open Backend.X64 Sys.KService
open ServiceResidentStage (Op Addr Trace Paid Handoff Ready Copied sites cost copyCost)
open Gate (S)
open Packet (data Code)
/-- A fetch, even at the final five-byte CALL, uses only live bytes in
this fragment. No padding beyond the linked interval is required. -/
theorem fetch_eq {m : Prime.Mem} (text : Code m) (pc : Nat) :
    fetch m pc = ServiceResidentStage.fetch pc := by
  unfold fetch ServiceResidentStage.fetch
  split
  · next lo =>
    have block := text 0x11e6cb 72 (by decide) (by decide)
    simp only [Nat.reduceSub, Nat.reduceAdd] at block
    rw [← block]
    apply congrArg (ServiceResidentStage.decodeWindow pc)
    apply List.ext_getElem
    · simp only [ServiceLoader.block, List.length_take, List.length_drop, List.length_ofFn]
      omega
    · intro i _ _
      simp only [ServiceLoader.block, List.getElem_take, List.getElem_drop, List.getElem_ofFn]
      congr 1
      omega
  · rfl

/-- The callee entry belongs to the separate guest execution relation. -/
theorem stop (x : XSt) : step ⟨0x10040f, x⟩ = none := by
  simp [step, fetch]

#print axioms fetch_eq
#print axioms stop

end FormLang.Architecture.ServiceResidentWitnessElf.Transfer
