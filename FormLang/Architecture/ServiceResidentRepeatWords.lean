import FormLang.Architecture.ServiceResidentRefill

namespace FormLang.Architecture.ServiceResidentWitnessElf.Repeat
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Packet (Code)
open Sys.KService (Bank)
open Sys.KResident (Header Batch Entry State play Store play_history)
open Sys.KReady.Progress (Call Round Drain drain_play maskFlag)
open ServicePilotRecurring (counter)
open ServicePilotLiveDecode (bytes)

variable {ram : BootByteWalk.Bytes} {origin : XSt} {h : Header}
variable {i count : Nat} {bank : Bank} {s y v : S}
variable {u w : Status} {b : Batch} {m j k : Nat}
variable {f st d l ops x e a pub fs t n z} {c : Call} {irq : Mask.Supply}
variable {r : Notify.Row ram origin f h.nonce st d l ops x e c [] a pub bank fs t n z}

theorem words (p : Permit.Accepted r h.enabled u w irq k s) : Issue.Words (machine s) := by
  intro i hi
  have fit := (Advance.account r.visit.receipt r.visit.ticket.words).1 i hi
  rw [r.visit.receipt.final.2.1 i hi] at fit
  rw [p.state.1.held i hi]
  exact fit

theorem kept (p : Permit.Accepted r h.enabled u w irq k s)
    (read : Refill.Loaded ram origin h e.frame.owner e.number bank s u w b j y v) :
    Issue.Kept origin (machine y) := by
  obtain ⟨_, _, _, _, _, saved, clean, code, text⟩ := read.start.keep read.scan.front
  refine ⟨code, (words p).keep ?_, saved, clean, text⟩
  intro a lo hi
  exact read.scan.front.keep a (by unfold Submit.Away; omega)

#print axioms words
#print axioms kept

end FormLang.Architecture.ServiceResidentWitnessElf.Repeat
