import FormLang.Architecture.ServiceResidentGateTrace

namespace FormLang.Architecture.ServiceResidentWitnessElf.Gate
open Backend.X64
open Dispatch.Low (Hit Stable touch)
open Sys.KReady.X64 (addr view)
open Sys.Kernel (CUR)
open Sys.KResident hiding Bytes
open Sys.KReady.Progress (Call Round Rounds)
open BootByteWalk (Bytes)

/-- Charge one RET per call and the 17-step admission guard per hit. -/
theorem Serving.billed {ram f nonce last x cs es y bill cost}
    (s : Serving ram f nonce last x cs es y bill cost) :
    cs.map Call.owner = es.map (fun e => e.frame.owner) ∧
    bill = Scheduler.cost (cs ++ [last]) + 1 + 18*cs.length := by
  induction s with
  | idle _ =>
    refine ⟨rfl, ?_⟩
    simp [Scheduler.cost]
    <;> omega
  | hit _ owner _ _ _ ih =>
    constructor
    · rw [List.map_cons, List.map_cons, owner, ih.1]
    · rw [List.cons_append, Scheduler.cost_cons, List.length_cons, ih.2]
      omega

theorem Serving.last {ram f nonce last x cs es y bill cost}
    (s : Serving ram f nonce last x cs es y bill cost) :
    ∃ w m, Scheduler.Miss w y m last ∧ y.r 0 = 0 := by
  induction s with
  | idle miss => exact ⟨_, _, miss, miss.result⟩
  | hit _ _ _ _ _ ih => exact ih

#print axioms Serving.billed
#print axioms Serving.last

end FormLang.Architecture.ServiceResidentWitnessElf.Gate
