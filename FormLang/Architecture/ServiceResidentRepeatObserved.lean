import FormLang.Architecture.ServiceResidentRepeatTotal
import FormLang.Architecture.ServiceResidentRepeatPrior
import FormLang.Architecture.ServiceResidentRepeatIdle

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
variable {ram : BootByteWalk.Bytes} {origin : XSt} {h : Header}
variable {i count : Nat} {bank : Bank} {s y v : S}
variable {u w : Status} {b : Batch} {m j k : Nat}
variable {f st d l ops x e a pub fs t n z} {c : Call} {irq : Mask.Supply}
variable {r : Notify.Row ram origin f h.nonce st d l ops x e c [] a pub bank fs t n z}
variable {o : Visit} {ph : Phase} {ie : Bool}

theorem observed (r : Notify.Row ram origin f h.nonce st d l ops x e c [] a pub bank fs t n z)
    (lit : Renew.Literal x.m.mem) (permit : Permit.Has h.enabled x e) (small : Within x e) (ie : Bool) :
    Cycle (h := h) r u w irq m ph ↔ drive origin ie u w irq m (latch (Refill.latch (Notify.beginAt pub a.first (Echo.cursor a) a.out))) = some ph ∧ Final ph := by
  refine ⟨fun p => p.execute ie,?_⟩
  rintro ⟨run,stop⟩
  rcases total r lit permit small u w irq with ⟨j,t,p⟩ | ⟨_,_,old,ready,idle⟩
  · obtain ⟨path,out⟩ := p.execute ie
    have time := (exact_time path out m).2.1.mp ⟨_,run,stop⟩
    subst j
    cases Option.some.inj (path.symm.trans run)
    exact p
  · obtain ⟨_,_,_,no,_⟩ := blocked old ready idle run
    exact (no stop).elim

theorem waiting (literal : Renew.Literal x.m.mem) (granted : Permit.Has h.enabled x e)
    (old : Notify.Cycle r u w k (.send s))
    (ready : Renew.Reader ram origin h.nonce e a bank s)
    (idle : Mask.Forever u w irq s ∨ ∃ i q, Mask.Stuck u w irq s i q)
    (run : drive origin ie u w irq m (latch (Refill.latch (Notify.beginAt pub a.first (Echo.cursor a) a.out))) = some ph) (left : Nat) :
    ¬ Final ph ∧ ∃ q, Cut (h := h) r ie u w irq m left ph q none := by
  obtain ⟨q,rfl,same,off,path⟩ := blocked old ready idle run
  refine ⟨off,?_⟩
  rcases Refill.prefix_run (h := h) r literal granted path with ⟨_,_,p,_⟩ | ⟨_,cut⟩
  · obtain ⟨done,out⟩ := p.execute ie
    obtain ⟨_,rfl,_,notFinal,_⟩ := Refill.blocked old ready idle done
    exact (notFinal out.1).elim
  · obtain ⟨_,p⟩ := cut left
    exact ⟨_,previous p same⟩

#print axioms observed
#print axioms waiting

end FormLang.Architecture.ServiceResidentWitnessElf.Repeat
