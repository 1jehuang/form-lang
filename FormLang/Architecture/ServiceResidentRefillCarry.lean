import FormLang.Architecture.ServiceResidentRefillDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Refill
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Sys.KResident (Header Batch Entry)
open Sys.KReady.Progress (Call Round)
open ServicePilotLiveDecode (bytes)

variable {ram : BootByteWalk.Bytes} {origin : XSt} {h : Header}
variable {i count : Nat} {bank : Sys.KService.Bank} {s y v : S}
variable {u w : Status} {b : Batch} {m j k : Nat}
variable {f st d l ops x e a pub fs t n z} {c : Call} {irq : Mask.Supply}
variable {r : Notify.Row ram origin f h.nonce st d l ops x e c [] a pub bank fs t n z}

theorem carried (p : Permit.Accepted r h.enabled u w irq k s) :
    Code s.base.m.mem ∧ ServiceResidentWipe.Scrub.Text (bytes (machine s)) := by
  obtain ⟨_, _, _, _, reader, _, _, choice, _⟩ := p.arrival
  have keep := choice.mask.path.keep
  constructor
  · apply reader.ready.armed.code.keep
    intro addr lo hi
    exact keep addr (by unfold Mask.Away; omega)
  · apply ServiceResidentWipe.Scrub.Text.move reader.ready.armed.text
    intro addr site
    unfold ServiceResidentWipe.Scrub.Site at site
    exact keep addr (by unfold Mask.Away; omega)

#print axioms carried

end FormLang.Architecture.ServiceResidentWitnessElf.Refill
