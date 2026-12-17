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
variable {f st d l ops x e a pub fs t n z} {c : Call} {irq : Mask.Supply}
variable {r : Notify.Row ram origin f h.nonce st d l ops x e c [] a pub bank fs t n z}
variable {ph : Phase} {ie : Bool}

/-- On this route the only prior terminals other than a newly accepted
mask are scrub endpoints (including the successful STOP). -/
theorem finish {q : Notify.Phase} (p : Renew.Cycle r u w irq m q)
    (same : latch q = .prior q) : Cycle (h := h) r u w irq m (.prior q) := by
  cases p with
  | wire old => exact .prior (.wire old)
  | later prev rd dec =>
    have o := Renew.Cycle.later prev rd dec
    obtain ⟨_,endAt⟩ := o.execute false
    unfold Done.finalState at same o endAt ⊢
    split at same
    next pc => rw [ite_eq_left pc] at o ⊢; exact .prior o
    next pc =>
      rw [ite_eq_right pc] at endAt
      rw [hand (s := _) endAt] at same
      contradiction

/-- No independent mask approval, packet decode or terminal classification
is required to recover the actual cycle from the clock. -/
theorem observed (r : Notify.Row ram origin f h.nonce st d l ops x e c [] a pub bank fs t n z)
    (lit : Renew.Literal x.m.mem) (permit : Permit.Has h.enabled x e) (ie : Bool) :
    Cycle (h := h) r u w irq m ph ↔
      drive origin ie u w irq m (latch (Notify.beginAt pub a.first (Echo.cursor a) a.out)) = some ph ∧ Final ph := by
  refine ⟨fun p => p.execute ie,?_⟩
  rintro ⟨run,out⟩
  rcases Refill.split run with ⟨q,rfl,same,path⟩ | ⟨k,s,j,t,rfl,rfl,path,pc,cpu⟩
  · exact finish ((Renew.observed r lit ie).mpr ⟨path,out.1⟩) same
  · have a0 := (Permit.observe r lit permit ie).mpr ⟨path,pc⟩
    exact .refill a0 (((start a0).observed ie irq).mpr ⟨cpu,out⟩)

theorem Cycle.unique {q : Phase} (p : Cycle (h := h) r u w irq m ph)
    (other : Cycle (h := h) r u w irq j q) : m = j ∧ ph = q := by
  obtain ⟨run,endAt⟩ := p.execute false
  obtain ⟨run',endAt'⟩ := other.execute false
  have eq := (exact_time run endAt j).2.1.mp ⟨q,run',endAt'⟩
  subst j
  exact ⟨rfl,Option.some.inj (run.symm.trans run')⟩

#print axioms finish
#print axioms observed
#print axioms Cycle.unique

end FormLang.Architecture.ServiceResidentWitnessElf.Refill
