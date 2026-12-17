import FormLang.Architecture.ServiceResidentRefillAll
import FormLang.Architecture.ServiceResidentRefillTotal
import FormLang.Architecture.ServiceResidentRefillBound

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
variable {left : Nat} {view : Refusal.View} {q : S} {p : Notify.Phase} {res : Done.State}

/-- Every defined cut, including a finite observation of a permanent wait
or a lost wake. No liveness or success hypothesis and no assumed endpoint. -/
theorem prefix_run (r : Notify.Row ram origin f h.nonce st d l ops x e c [] a pub bank fs t n z)
    (lit : Renew.Literal x.m.mem) (permit : Permit.Has h.enabled x e)
    (run : drive origin ie u w irq m (latch (Notify.beginAt pub a.first (Echo.cursor a) a.out)) = some ph) :
    (∃ j last, Cycle (h := h) r u w irq j last ∧ m ≤ j ∧ (Final ph ↔ m = j) ∧
      (∃ view, Cut (h := h) r ie u w irq m (j-m) ph view) ∧
      drive origin ie u w irq (j-m) ph = some last) ∨
    ((∀ j last, drive origin ie u w irq j (latch (Notify.beginAt pub a.first (Echo.cursor a) a.out)) = some last → ¬ Final last) ∧
      ∀ left, ∃ view, Cut (h := h) r ie u w irq m left ph view) := by
  rcases total r lit permit u w irq with ⟨_,_,p⟩ | ⟨_,_,old,ready,idle⟩
  · exact .inl ⟨_,_,p,p.cut run⟩
  right
  refine ⟨?_,?_⟩
  · intro j last path
    obtain ⟨_,rfl,_,notFinal,_⟩ := blocked old ready idle path
    exact fun h => notFinal h.1
  · obtain ⟨q,rfl,same,_,path⟩ := blocked old ready idle run
    rcases Renew.prefix_run r lit path with ⟨_,_,p,_⟩ | ⟨_,cut⟩
    · obtain ⟨done,out⟩ := p.execute ie
      exact (Renew.no_exit old ready idle ie done out).elim
    · intro left
      obtain ⟨_,p⟩ := cut left
      rw [← same]
      exact ⟨_,lifted p⟩

/-- Every observed packet or teardown prefix recovers its live permit,
not just the completed CALL. Only the time after that permit is capped. -/
theorem admitted (r : Notify.Row ram origin f h.nonce st d l ops x e c [] a pub bank fs t n z)
    (lit : Renew.Literal x.m.mem) (permit : Permit.Has h.enabled x e)
    (run : drive origin ie u w irq m (latch (Notify.beginAt pub a.first (Echo.cursor a) a.out)) = some (.read res)) :
    ∃ k s j n endAt q, m = k+j ∧ Permit.Accepted r h.enabled u w irq k s ∧
      Outcome ram origin h e.frame.owner e.number bank s u w n endAt ∧ j ≤ n ∧ n ≤ 34560090532 ∧
      Slice origin ie u w s j (n-j) res q := by
  rcases Refill.split run with ⟨_,eq,_⟩ | ⟨k,s,j,t,rfl,eq,path,pc,cpu⟩
  · contradiction
  cases eq
  have permit := (Permit.observe r lit permit ie).mpr ⟨path,pc⟩
  obtain ⟨n,last,p⟩ := (start permit).total u w
  obtain ⟨full,out⟩ := p.execute ie irq
  have le : j ≤ n := Nat.le_of_not_lt fun lt => by
    have past := (Relay.first full out).2.1 j lt
    rw [cpu] at past
    contradiction
  obtain ⟨_,q,cut⟩ := p.cut ie le
  cases Option.some.inj (cpu.symm.trans (cut.reached irq))
  exact ⟨_,_,_,_,_,q,rfl,permit,p,le,p.bound.2.1,cut⟩

#print axioms prefix_run
#print axioms admitted

end FormLang.Architecture.ServiceResidentWitnessElf.Refill
