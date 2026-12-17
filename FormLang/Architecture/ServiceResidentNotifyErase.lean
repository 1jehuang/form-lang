import FormLang.Architecture.ServiceResidentNotifyRow

namespace FormLang.Architecture.ServiceResidentWitnessElf.Notify
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Done (attempted wrote Delivered price)
open Sys.KResident (putLE Entry)
open Sys.KReady.Progress (Call Round)
variable {ram f nonce st d j ops x e a v bank fs t n z}
variable {origin : XSt} {c : Call} {gs : List Entry} {y : XSt}
variable {u w : Status} {k : Nat} {b : Phase}
variable {r : Row ram origin f nonce st d j ops x e c gs a v bank fs t n z}

open ServiceResidentWipe
open ServicePilotLiveDecode (bytes)

/-- Both the prior wire refusal and a refused NEXT erase the resident projection. -/
theorem Cycle.erased {base wipe} (q : Cycle r u w k (post (.scrub base wipe))) :
    wipe.out = some (0xf4,0x11) ∧
    Scrub.ram (bytes (machine base)) wipe.stores = ServiceResidentWipe.wipe resident (bytes (machine base)) ∧
    Cleared (Scrub.ram (bytes (machine base)) wipe.stores) ∧
    wipe.zf = true ∧ wipe.df = false ∧ wipe.ie = false ∧
    ∀ q, q < 16 → wipe.r q = if q = 0 then 0x11 else if q = 4 then 0x11b020 else 0 := by
  cases q with
  | wire prior =>
    cases prior with
    | refused ex => exact ex.erased
  | drain _ _ path =>
    cases path with
    | refused _ recov =>
      have h := recov.cleanup (fun _ => none)
      exact ⟨h.out, h.wiped, h.zero, h.flags.1, h.flags.2.1, h.flags.2.2, h.registers⟩

#print axioms Cycle.erased

end FormLang.Architecture.ServiceResidentWitnessElf.Notify
