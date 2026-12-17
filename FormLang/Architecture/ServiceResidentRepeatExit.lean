import FormLang.Architecture.ServiceResidentRepeatBatch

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
open ServiceResidentWipe

theorem fail_closed {origin x st d i r out v} (a : Refusal.Recovery origin x st d i r out v)
    (ie : Bool) (u w : Status) (irq : Mask.Supply) :
    Refusal.run origin ie u w irq 20534 (.fault i r out ⟨0x11e77c,x⟩) = some (.post (.scrub v (Done.last v false))) ∧
    (Done.last v false).out = some (0xf4,0x11) ∧
    Scrub.ram (bytes (machine v)) (Done.last v false).stores = wipe resident (bytes (machine v)) ∧
    Cleared (Scrub.ram (bytes (machine v)) (Done.last v false).stores) ∧
    (Done.last v false).zf = true ∧ (Done.last v false).df = false ∧ (Done.last v false).ie = false ∧
    ∀ q, q < 16 → (Done.last v false).r q = if q = 0 then 0x11 else if q = 4 then 0x11b020 else 0 := by
  have e := (a.again u w).cleanup irq
  have edge := Refusal.back a.edge origin ie u w irq i r out
  have finish := Refusal.post (Submit.cleanup e ie).1
  exact ⟨Refusal.link edge finish, e.out, e.wiped, e.zero, e.flags.1, e.flags.2.1,
    e.flags.2.2, e.registers⟩

#print axioms fail_closed
end FormLang.Architecture.ServiceResidentWitnessElf.Repeat
