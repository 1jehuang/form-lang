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
variable {u w : Status} {b : Batch} {m j k : Nat}

theorem wipe (p : Notify.Recovery origin u w y v) (ie : Bool) {k : Nat} (le : k ≤ 20532) :
    ∃ (q : S) (t : Done.State), Notify.snapshot (Notify.post t) = some ⟨q.reads,q.rx,q.sent,machine q⟩ ∧
      q.reads = y.reads ∧ q.rx = y.rx ∧ q.sent = y.sent ∧ q.base.m.mem = y.base.m.mem ∧
      Renew.cleanup (20532-k) (Notify.post t) ∧
      ∀ (u' w' : Status) (g : Mask.Supply), Relay.cpu origin ie u' w' g k (.active y) = some t := by
  have lift (t : Done.State) (u' w' : Status) (g : Mask.Supply)
      (run : Notify.drive origin ie u' w' g k (Notify.target ie y) = some (Notify.post t)) :
      Relay.cpu origin ie u' w' g k (.active y) = some t := by
    rw [Notify.target, ite_eq_left p.pc] at run
    have h := Renew.drive_prior run
    change Renew.drive origin ie u' w' g k (Notify.post (Done.hand ie y)) = some (Notify.post t) at h
    rw [Renew.post_run] at h
    have start : Done.hand ie y = .active y := by simp [Done.hand, p.pc]
    rw [← start, Relay.post_eq (p.again u' w').body p.saved.pc]
    cases e : Done.runAt origin ie u' w' g k (Done.hand ie y) <;> rw [e] at h <;> cases h
    rfl
  by_cases lt : k < 9
  · obtain ⟨q,_,rest,rd,rx,sent,mem,run⟩ := p.return_at ie k (Nat.le_of_lt lt)
    have away : q.pc ≠ 0x1003da := by
      rw [show 9-k = (8-k)+1 by omega] at rest
      obtain ⟨access,_⟩ := rest
      have := access.lo
      omega
    simp only [Done.hand, ite_eq_right away] at run
    exact ⟨q,.active q,rfl,rd,rx,sent,mem,True.intro,fun a b g => lift _ a b g (run a b g)⟩
  · obtain ⟨z,pre,out,probes,stores,run⟩ := p.wipe_at ie (k-9) (by omega)
    rw [show 9+(k-9) = k by omega] at run
    refine ⟨v,.scrub v z,rfl,p.reads,p.rx,p.sent,p.mem,?_,fun a b g => lift _ a b g (run a b g)⟩
    exact ⟨false,k-9,by change k-9+(20532-k) = 20523; omega,pre,out,probes,stores⟩

#print axioms wipe
end FormLang.Architecture.ServiceResidentWitnessElf.Refill
