import FormLang.Architecture.ServiceResidentRefusalExchange

namespace FormLang.Architecture.ServiceResidentWitnessElf.Refusal
open Backend.X64
open ServicePilotLiveDecode (bytes)
open ServicePilotWirePoll (Status)
open ServiceResidentWipe
open Sys.KResident (Entry)
open Packet (Code)

theorem Exchange.erased {origin v st d i r out n w t}
    (h : Exchange origin v st d i r out n (.post (.scrub w t))) :
    t.out = some (0xf4,0x11) ∧
    Scrub.ram (bytes (Enroll.machine w)) t.stores = wipe resident (bytes (Enroll.machine w)) ∧
    Cleared (Scrub.ram (bytes (Enroll.machine w)) t.stores) ∧
    t.zf = true ∧ t.df = false ∧ t.ie = false ∧
    ∀ q, q < 16 → t.r q = if q = 0 then 0x11 else if q = 4 then 0x11b020 else 0 := by
  cases h with
  | short _ recov | refused _ _ recov =>
    have e := recov.cleanup (fun _ => none)
    exact ⟨e.out, e.wiped, e.zero, e.flags.1, e.flags.2.1, e.flags.2.2, e.registers⟩

#print axioms Exchange.erased

end FormLang.Architecture.ServiceResidentWitnessElf.Refusal
