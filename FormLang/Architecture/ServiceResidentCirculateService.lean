import FormLang.Architecture.ServiceResidentCirculateChain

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
/-- Classification of one charged service unit. The middle interval is
an offset in a certified guest reference event, not a claim about a
controller state or a hardware instruction at that offset. -/
def ServiceCut (ram : BootByteWalk.Bytes) (dev : Preemption.Device) (x : XSt)
    (e : Entry) (a : Report) (io : Channels) (k : Nat) :=
  ∃ q last result steps, Resume.Jump ram dev x e a q last result steps ∧
    let stage := ServiceResidentStage.cost q.code.length
    (k < stage ∧ ∃ p, Resume.Quiet k (.stage io (Transfer.entry a.charged)) p ∧
      Resume.OnStage e a q io k p) ∨
    (stage ≤ k ∧ k < stage + (steps+3) ∧ steps+3 ≤ 24398) ∨
    (∃ j, k = stage + (steps+3) + j ∧ j < 4126 ∧ ∃ p,
      Resume.Quiet j (Resume.returned io a.target.cpu last) p ∧
      Resume.OnReset a last result io j p)

theorem service_at {ram f nonce n x e a} (p : Work ram f nonce n x e a)
    (io : Channels) {k} (lt : k < ServiceResident.billed e) :
    ServiceCut ram (f n) x e a io k := by
  rw [← p.limits.1] at lt
  by_cases paid : ∃ q, Issue.choice x e = .run q
  · obtain ⟨q,eq⟩ := paid
    obtain ⟨last,result,steps,h⟩ := p.jump eq
    refine ⟨q,last,result,steps,h,?_⟩
    let stage := ServiceResidentStage.cost q.code.length
    rw [h.price] at lt
    change k < stage + (steps+3) + 4126 at lt
    by_cases pre : k < stage
    · exact .inl ⟨pre,h.stage_at io k (Nat.le_of_lt pre)⟩
    by_cases guest : k < stage + (steps+3)
    · exact .inr (.inl ⟨Nat.le_of_not_lt pre,guest,h.bound⟩)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt guest)
    have early : j < 4126 := by omega
    exact .inr (.inr ⟨j,rfl,early,h.reset_at io j (Nat.le_of_lt early)⟩)
  · rw [(p.limits.2.2.1 paid).1] at lt
    contradiction

#print axioms service_at

end FormLang.Architecture.ServiceResidentWitnessElf.Circulate
