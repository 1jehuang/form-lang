import FormLang.Architecture.ServiceResidentNotifyView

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

private theorem post_ne_scan {ie irq ack tail} (left : Nat) (q : Done.State) :
    Advance.drive origin ie u w irq left (.wire (.post q)) ≠ some (.scan ack tail) := by
  induction left generalizing q with
  | zero => simp [Advance.drive]
  | succ n ih =>
    rw [Advance.drive, Advance.tick, Refusal.step]
    cases Done.stepAt origin ie u w irq q with
    | none => simp
    | some q' => exact ih q'

theorem Cut.before {ie i left ph s ack tail irq} (p : Cut r ie u w i left (arrive ph) s)
    (rest : Advance.drive origin ie u w irq left ph = some (.scan ack tail)) (extra : Nat) :
    Cut r ie u w i (left+extra) (arrive ph) s := by
  refine { p with wipe := ?_ }
  cases ph with
  | wire h =>
    cases h with
    | post q => exact (post_ne_scan left q rest).elim
    | ack | send | fault => exact True.intro
  | scan _ h => cases h <;> first | exact True.intro | (simp only [arrive]; split <;> exact True.intro)

#print axioms Cut.before

end FormLang.Architecture.ServiceResidentWitnessElf.Notify
