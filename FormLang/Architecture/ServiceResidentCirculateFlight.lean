import FormLang.Architecture.ServiceResidentResume

namespace FormLang.Architecture.ServiceResidentWitnessElf.Circulate
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Packet (Code)
open Sys.KService (Bank)
open Sys.KResident (Header Batch Entry State play Store History play_history)
open Sys.KReady.Progress (Call Round Drain Fragment Invocation drain_play maskFlag)
open ServicePilotRecurring (counter)
open ServicePilotLiveDecode (bytes)
open Sys.KService (Request)
open Sys.KServiceSession (Frame)
open Repeat (Channels)
open Resume (Work Report)

theorem flight {ram f nonce count x e a} (p : Work ram f nonce count x e a)
    (origin : XSt) (ie : Bool) (u w : Status) (irq : Mask.Supply) (io : Channels) :
    Resume.Flight ram origin ie u w irq (f count) x e a io
      (Resume.latch (.issue io (Packet.entry x))) (Repeat.toll x e) := by
  have parsed := p.settled.issue.parsed
  have front := Repeat.packet parsed.result.path origin ie u w irq io
  rw [parsed.price, parsed.dest] at front
  have back := Repeat.decision p.settled.issue.path origin ie u w irq io
  have exit := Issue.terminal (Issue.choice x e)
  have ne : Issue.target (Issue.choice x e) ≠ 0x11e77c := by
    unfold Issue.exit at exit
    omega
  rw [show Repeat.branch io ⟨Issue.target (Issue.choice x e),_⟩ = _ from ite_eq_right ne] at back
  exact p.fly (Resume.prior (Repeat.link front back))

theorem charge {ram f nonce count x e a} (p : Work ram f nonce count x e a) :
    17 ≤ Repeat.toll x e ∧ Repeat.toll x e ≤ 110 ∧
    698 ≤ Repeat.toll x e + Resume.bill e ∧ Repeat.toll x e + Resume.bill e ≤ 30617 := by
  have bounds : 17 ≤ Repeat.toll x e ∧ Repeat.toll x e ≤ 110 := by
    obtain ⟨lo, hi, _⟩ := Issue.duration p.settled.issue
    unfold Issue.elapsed at lo hi
    unfold Repeat.toll
    omega
  obtain ⟨eq, cap, skip, run⟩ := p.limits
  have delay : Answer.delay e.response ≤ 9 := by
    by_cases yes : ∃ q, Issue.choice x e = .run q
    · obtain ⟨q, h⟩ := yes
      have := (run q h).2
      omega
    · rw [(skip yes).2]; decide
  unfold Resume.bill Resume.writing
  omega

#print axioms flight
#print axioms charge

end FormLang.Architecture.ServiceResidentWitnessElf.Circulate
