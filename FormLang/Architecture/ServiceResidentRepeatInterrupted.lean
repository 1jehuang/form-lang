import FormLang.Architecture.ServiceResidentRepeatPartial
import FormLang.Architecture.ServiceResidentRepeatMask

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

theorem Blocked.selected {ram origin f nonce n bank x cs es bad xs a k}
    (h : Blocked ram origin f nonce n bank x cs es bad xs a k) {c tail m} (hits : cs = c::tail)
    (sp : x.r RSP = 0x11af90) (active : x.r 13 = m) :
    ∃ e sel, es.head? = some e ∧ Scheduler.Pick x sel m c ∧ c.owner = e.frame.owner ∧
      ((xs.head? = some sel ∧ Issue.At ram f nonce sel e ∧ n < 2^64-1) ∨
       (xs = [] ∧ n = 2^64-1 ∧ ∃ tail, Overflow ram origin nonce bank e tail sel bad)) := by
  subst cs m
  cases h with
  | stop pick owner _ overflow =>
    exact ⟨_, _, rfl, (Repeat.mask pick sp).symm ▸ pick, owner,
      .inr ⟨rfl, rfl, _, overflow⟩⟩
  | hit pick owner issued settled _ =>
    refine ⟨_, _, rfl, (Repeat.mask pick sp).symm ▸ pick, owner, .inl ⟨rfl, issued, ?_⟩⟩
    obtain ⟨_, _, delivery⟩ := settled.projected
    have limit := delivery.limit
    rw [delivery.number] at limit
    omega

#print axioms Blocked.selected
end FormLang.Architecture.ServiceResidentWitnessElf.Repeat
