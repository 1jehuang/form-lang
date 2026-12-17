import FormLang.Architecture.ServiceResidentRefillObserved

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
variable {r : Notify.Row ram origin f h.nonce st d l ops x e c [] a pub bank fs t n z}
variable {ph : Phase} {ie : Bool}

/-- Every admitted packet has a finite reader budget. The only potentially
nonterminal part of the joint clock is still the idle mask wait. -/
def Behavior (r : Notify.Row ram origin f h.nonce st d l ops x e c [] a pub bank fs t n z) (u w : Status) (irq : Mask.Supply) :=
  (∃ m ph, Cycle (h := h) r u w irq m ph) ∨
  ∃ k s, Notify.Cycle r u w k (.send s) ∧ Renew.Reader ram origin h.nonce e a bank s ∧
    (Mask.Forever u w irq s ∨ ∃ i q, Mask.Stuck u w irq s i q)

theorem total (r : Notify.Row ram origin f h.nonce st d l ops x e c [] a pub bank fs t n z)
    (lit : Renew.Literal x.m.mem) (permit : Permit.Has h.enabled x e)
    (u w : Status) (irq : Mask.Supply) : Behavior (h := h) r u w irq := by
  rcases Renew.total r lit u w irq with ⟨n,q,cycle⟩ | blocked
  · rcases latch_cases q with same | ⟨s,rfl,pc⟩
    · exact .inl ⟨_,_,finish cycle same⟩
    · have admission := (Permit.observe r lit permit false).mpr ⟨(cycle.execute false).1,pc⟩
      obtain ⟨_,_,o⟩ := (start admission).total u w
      exact .inl ⟨_,_,.refill admission o⟩
  · exact .inr blocked

/-- Silence and a missing wake are not failures with fabricated timeouts.
All defined observations are still on the prior, nonterminal clock. -/
theorem blocked (old : Notify.Cycle r u w k (.send s))
    (ready : Renew.Reader ram origin h.nonce e a bank s)
    (idle : Mask.Forever u w irq s ∨ ∃ i q, Mask.Stuck u w irq s i q)
    (run : drive origin ie u w irq m (latch (Notify.beginAt pub a.first (Echo.cursor a) a.out)) = some ph) :
    ∃ q, ph = .prior q ∧ latch q = .prior q ∧ ¬ Notify.Final q ∧
      Renew.drive origin ie u w irq m (Notify.beginAt pub a.first (Echo.cursor a) a.out) = some q := by
  rcases Refill.split run with ⟨q,eq,same,path⟩ | ⟨_,_,_,_,_,_,path,pc,_⟩
  · exact ⟨q,eq,same,Renew.no_exit old ready idle ie path,path⟩
  · exact (Renew.no_exit old ready idle ie path pc).elim

#print axioms Behavior
#print axioms total
#print axioms blocked

end FormLang.Architecture.ServiceResidentWitnessElf.Refill
