import FormLang.Architecture.ServiceResidentRefillBatch
import FormLang.Architecture.ServiceResidentRefillErased
import FormLang.Architecture.ServiceResidentRefillExclude
import FormLang.Architecture.ServiceResidentRefillIdle
import FormLang.Architecture.ServiceResidentRefillOffer
import FormLang.Architecture.ServiceResidentRefillPick
import FormLang.Architecture.ServiceResidentRefillPrefix
import FormLang.Architecture.ServiceResidentRefillTime

/-! Live refill after a drained batch. The second reader uses the original
absolute input positions and state, not the first-batch installation. The
projection ends at the translated scheduler CALL or certified teardown. -/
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

/-- The scheduled STOP precludes even the first instruction of packet intake. -/
theorem closed (r : Notify.Row ram origin f h.nonce st d l ops x e c [] a pub bank fs t n z)
    (lit : Renew.Literal x.m.mem) (permit : Permit.Has h.enabled x e)
    {lo hi : Nat} (stop : Renew.Scheduled r k s lo hi) (ie : Bool) (irq : Mask.Supply)
    (m : Nat) (res : Done.State) :
    drive origin ie st d irq m (latch (Notify.beginAt pub a.first (Echo.cursor a) a.out)) ≠ some (.read res) := by
  intro run
  rcases Refill.split run with ⟨_,eq,_⟩ | ⟨_,_,_,_,_,_,path,pc,_⟩
  · contradiction
  · exact Permit.closed r lit permit stop ie irq _ _ pc path

#print axioms closed

/-- Apply to the series returned by `Issue.Dispatch.permitted`. For any
occurrence, including repeated owners, identify its actual publication.
After a drain, reaching the next CALL is equivalent to matching input at
the original offsets. No success, fresh account bank or new grant premise. -/
theorem atIndex {es xs slots ns rs}
    (series : Permit.Series ram origin f h.nonce h.enabled st d l ops es xs slots ns rs)
    (row : es[i]? = some e) :
    ∃ x a pub bank fs t n z c gs tail, xs[i]? = some x ∧ slots[i]? = some a ∧
      ns[i]? = some n ∧ (Advance.upcoming rs)[i]? = some c ∧ es.drop (i+1) = gs ++ tail ∧
      Renew.Literal x.m.mem ∧ Permit.Has h.enabled x e ∧
      ∃ r : Notify.Row ram origin f h.nonce st d l ops x e c gs a pub bank fs t n z,
      gs = [] → ∀ (ie : Bool) (u w : Status) (irq : Mask.Supply) (m : Nat),
        (∃ v : S, drive origin ie u w irq m (latch (Notify.beginAt pub a.first (Echo.cursor a) a.out)) = some (.read (.active v)) ∧
          v.pc = 0x11ec40) ↔
        Permit.requested a w ≠ 0 ∧ Permit.requested a w &&& h.enabled = Permit.requested a w ∧
        ∃ n s lo hi b j, Notify.Cycle r u w n (.send s) ∧ Permit.Sample u w irq s lo hi ∧
          Submit.ReadyRows h (Permit.requested a w) u w hi (Echo.cursor a+19) j b ∧
          m = n+Mask.acceptedCost (lo-s.reads) (hi-lo)+Submit.price b hi j := by
  obtain ⟨x,a,pub,bank,fs,t,n,z,c,gs,tail,hx,ha,hn,hc,rest,r,lit,permit⟩ := series.atIndex row
  refine ⟨x,a,pub,bank,fs,t,n,z,c,gs,tail,hx,ha,hn,hc,rest,lit,permit,r,?_⟩
  intro drain ie u w irq m
  subst gs
  exact offered r lit permit ie

#print axioms atIndex
end FormLang.Architecture.ServiceResidentWitnessElf.Refill
