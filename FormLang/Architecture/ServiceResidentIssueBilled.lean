import FormLang.Architecture.ServiceResidentIssueSequence

namespace FormLang.Architecture.ServiceResidentWitnessElf.Issue
open Backend.X64
open Dispatch.Low (touch)
open Scrub.Low (byte)
open Admission (account bankLayout)
open Gate (S)
open Packet (data Code)
open Sys.KService (Bank)
open Sys.KResident hiding Bytes
open BootByteWalk (Bytes)
open ServicePilotRecurring (counter)
open ServicePilotLiveDecode (bytes)
open Sys.KReady.Progress (Call Round Rounds)
open ServiceResidentCalls (work)

/-- The actual service index agrees with the selected job's price. -/
theorem Settled.billed {ram f nonce n s t fs x e y w b j}
    (d : Settled ram f nonce n s t fs x e y w b j) : j = ServiceResident.billed e := by
  obtain ⟨_, _, delivery⟩ := d.projected
  have selected : (choice x e).job = work e := delivery.selected
  rw [ServiceResident.billed, ← selected]
  have service := d.service
  generalize choice x e = decision at service ⊢
  generalize e.response = response at service
  cases service with
  | reject | cancel => rfl
  | invoke _ inv _ =>
    obtain ⟨_, ref⟩ := inv.ref.uninterrupted
    rw [ref.run.price ref.start.entry]
    rfl

theorem Sweep.billed {ram f nonce last x cs es z xs ops a k}
    (s : Sweep ram f nonce last x cs es z xs ops a k) :
    k = (es.map ServiceResident.billed).sum := by
  induction s with
  | idle => rfl
  | hit _ _ _ _ _ d _ ih => rw [List.map_cons, List.sum_cons, d.billed, ih]

#print axioms Settled.billed
#print axioms Sweep.billed

end FormLang.Architecture.ServiceResidentWitnessElf.Issue
