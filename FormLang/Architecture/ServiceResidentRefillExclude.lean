import FormLang.Architecture.ServiceResidentRefillExecute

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
variable {f st d l ops x e a pub fs t n z} {c : Call} {irq : Mask.Supply}
variable {r : Notify.Row ram origin f h.nonce st d l ops x e c [] a pub bank fs t n z}
variable {ph : Phase} {ie : Bool}

theorem excluded (r : Notify.Row ram origin f h.nonce st d l ops x e c [] a pub bank fs t n z)
    (lit : Renew.Literal x.m.mem) (permit : Permit.Has h.enabled x e)
    {i : Nat} (sel : i ∈ Sys.KResident.owners (Permit.requested a w))
    (no : i ∉ Sys.KResident.owners h.enabled) (b : Done.State) :
    drive origin ie u w irq m (latch (Notify.beginAt pub a.first (Echo.cursor a) a.out)) ≠
      some (.read b) := by
  intro run
  rcases Refill.split run with ⟨_,bad,_⟩ | ⟨_,_,_,_,_,_,pre,pc,_⟩
  · cases bad
  · exact Permit.excluded r lit permit sel no pc pre

#print axioms excluded

end FormLang.Architecture.ServiceResidentWitnessElf.Refill
