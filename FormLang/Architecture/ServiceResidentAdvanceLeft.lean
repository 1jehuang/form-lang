import FormLang.Architecture.ServiceResidentAdvanceCut

namespace FormLang.Architecture.ServiceResidentWitnessElf.Advance
open Backend.X64
open ServicePilotLiveDecode (bytes)
open ServicePilotWirePoll (Status)
open ServiceResidentWipe
open Sys.KResident (Entry)
open Packet (Code)
open Sys.KReady.Progress (Call Invocation maskFlag Fragment Round)
open Sys.Kernel (CUR)
variable {ram f nonce st d j ops x e a v bank fs t n z}
variable {origin : XSt} {c : Call} {gs : List Entry} {y : XSt}
variable {u w : Status} {k : Nat} {b : Phase}
variable {r : Visit ram origin f nonce st d j ops x e c gs a v bank fs t n z}

private theorem post_ne_ack {ie irq ack} (left : Nat) (q : Done.State) :
    Refusal.run origin ie u w irq left (.post q) ≠ some (.ack ack) := by
  induction left generalizing q with
  | zero => simp [Refusal.run]
  | succ n ih =>
    rw [Refusal.run, Refusal.step]
    cases Done.stepAt origin ie u w irq q with
    | none => simp
    | some q' => exact ih q'

theorem Cut.before_ack {ie i left ph s ack} (p : Cut r ie u w i left (latch ph) s) {irq}
    (tail : Refusal.run origin ie u w irq left ph = some (.ack ack)) (more : Nat) :
    Cut r ie u w i (left+more) (latch ph) s := by
  refine { p with wipe := ?_ }
  cases ph with
  | post q => exact (post_ne_ack left q tail).elim
  | ack z => simp only [latch]; split <;> exact True.intro
  | send | fault => exact True.intro

#print axioms Cut.before_ack

end FormLang.Architecture.ServiceResidentWitnessElf.Advance
