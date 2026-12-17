import FormLang.Architecture.ServiceResidentRepeatClock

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

theorem packet {i n s t} (p : Packet.Trail i n s t) (origin : XSt) (ie : Bool)
    (u w : Status) (irq : Mask.Supply) (io : Channels) :
    drive origin ie u w irq n (branch io s) = some (branch io t) := by
  induction n generalizing s with
  | zero => rw [show s = t from p, drive]
  | succ n ih =>
    obtain ⟨safe,v,q,r⟩ := p
    have ne : s.pc ≠ 0x11e77c := Nat.ne_of_lt (Nat.lt_trans safe.upper (by decide))
    have src : branch io s = .issue io s := ite_eq_right ne
    rw [src,drive,tick,Issue.advance,ite_eq_left safe.upper,Packet.advance,
      ite_eq_right (Nat.not_lt_of_le safe.lower),q]
    exact ih r

theorem decision {i n s t} (p : Issue.Trail i n s t) (origin : XSt) (ie : Bool)
    (u w : Status) (irq : Mask.Supply) (io : Channels) :
    drive origin ie u w irq n (branch io s) = some (branch io t) := by
  induction n generalizing s with
  | zero => rw [show s = t from p, drive]
  | succ n ih =>
    obtain ⟨safe,v,q,r⟩ := p
    have loc := safe.inside
    unfold Issue.Inside at loc
    have ne : s.pc ≠ 0x11e77c := by omega
    have ge : 0x11e63a ≤ s.pc := by omega
    have src : branch io s = .issue io s := ite_eq_right ne
    rw [src,drive,tick,Issue.advance,ite_eq_right (Nat.not_lt_of_le ge),q]
    exact ih r

theorem failed {origin ie u w irq n s t} (p : Refusal.run origin ie u w irq n s = some t) :
    drive origin ie u w irq n (.failed s) = some (.failed t) := by
  induction n generalizing s with
  | zero => rw [Option.some.inj (show some s = some t from p),drive]
  | succ n ih =>
    rw [Refusal.run] at p
    rw [drive,tick]
    cases h : Refusal.step origin ie u w irq s with
    | none => rw [h] at p; contradiction
    | some v => rw [h] at p; exact ih (s := v) p

#print axioms packet
#print axioms decision
#print axioms failed

end FormLang.Architecture.ServiceResidentWitnessElf.Repeat
