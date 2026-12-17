import FormLang.Architecture.ServiceResidentRenewView

namespace FormLang.Architecture.ServiceResidentWitnessElf.Renew
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Sys.KResident (putLE Entry)
open Sys.KReady.Progress (Call Round)
variable {ram f nonce st d j ops x e a v bank fs t n z}
variable {origin : XSt} {c : Call} {gs : List Entry} {y : XSt}
variable {u w : Status} {k : Nat}
variable {r : Notify.Row ram origin f nonce st d j ops x e c [] a v bank fs t n z} {irq : Mask.Supply}
variable {s : S} {b : Notify.Phase}
variable {ie : Bool} {i left : Nat} {ph : Notify.Phase} {view : Refusal.View} {q : S}

private theorem post_ne_send (left : Nat) (a : Done.State) :
    Notify.drive origin ie u w irq left (.shared (.wire (.post a))) ≠ some (.send s) := by
  induction left generalizing a with
  | zero => simp [Notify.drive]
  | succ n ih =>
    rw [Notify.drive, Notify.tick, Advance.tick, Refusal.step]
    cases Done.stepAt origin ie u w irq a with
    | none => simp
    | some a' => exact ih a'

theorem before (p : Notify.Cut r ie u w i left ph view) {newLeft : Nat}
    (rest : Notify.drive origin ie u w irq left ph = some (.send s)) :
    Notify.Cut r ie u w i newLeft ph view := by
  refine { p with wipe := ?_ }
  cases ph with
  | send => exact True.intro
  | shared a =>
    cases a with
    | scan => exact True.intro
    | wire h =>
      cases h with
      | post a => exact (post_ne_send left a rest).elim
      | ack | send | fault => exact True.intro

#print axioms before

end FormLang.Architecture.ServiceResidentWitnessElf.Renew
