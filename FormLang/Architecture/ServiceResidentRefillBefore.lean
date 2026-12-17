import FormLang.Architecture.ServiceResidentRefillObserved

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
variable {ph : Phase} {ie : Bool}

open ServiceResidentWipe in
open ServiceResidentWipe in
private theorem scrub_ne_active (left : Nat) (v : S) (a : Scrub.S) :
    Renew.drive origin ie u w irq left (Notify.post (.scrub v a)) ≠
      some (Notify.post (.active s)) := by
  induction left generalizing a with
  | zero => simp [Renew.drive, Notify.post]
  | succ n ih =>
    rw [Renew.drive, Renew.tick, Notify.post, Notify.tick, Advance.tick, Refusal.step,
      Done.stepAt]
    cases Scrub.step (Scrub.ram (bytes (machine v))) (Scrub.live (bytes (machine v))) a with
    | none => simp
    | some a' => exact ih a'

theorem before {q : Notify.Phase} {view : Refusal.View} {left newLeft : Nat}
    (p : Renew.Cut r ie u w irq m left q view)
    (rest : Renew.drive origin ie u w irq left q = some (Notify.post (.active s))) :
    Renew.Cut r ie u w irq m newLeft q view := by
  refine { p with wipe := ?_ }
  unfold Renew.cleanup
  split
  · exact (scrub_ne_active left _ _ rest).elim
  · trivial

#print axioms before

end FormLang.Architecture.ServiceResidentWitnessElf.Refill
