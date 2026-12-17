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

theorem decline {ie irq} (bad : Submit.Rejected ram origin h u w s k y v) :
    Relay.cpu origin ie u w irq (k+20532) (.active s) = some (.scrub v (Done.last v false)) ∧
    Relay.Terminal (.scrub v (Done.last v false)) ∧
    (Done.last v false).out = some (0xf4,0x11) ∧
    ServiceResidentWipe.Cleared (ServiceResidentWipe.Scrub.ram (bytes (machine v)) (Done.last v false).stores) := by
  have e := bad.endAt irq
  obtain ⟨run, stop⟩ := Submit.cleanup e ie
  have hand : Done.hand ie y = .active y := ite_eq_right (by rw [bad.pc]; decide)
  refine ⟨?_, stop, e.out, e.zero⟩
  have front := Relay.intake bad.path.path origin ie irq
  rw [Relay.cpu_add, front, Option.bind_some, ← hand, Relay.post_eq bad.ret bad.back.pc]
  exact run

#print axioms decline

end FormLang.Architecture.ServiceResidentWitnessElf.Refill
