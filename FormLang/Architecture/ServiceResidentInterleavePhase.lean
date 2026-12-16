import FormLang.Architecture.ServiceResidentInterleaveDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Done.Bus
open Backend.X64
open ServicePilotWirePoll (Status)
open ServiceResidentWipe ServiceResidentBus
open BootByteWalk (Bytes)
open Nonce.Shared (backing fill blend)
open Enroll (S Core machine point)
open Enroll.Fabric (overlay)

open ServicePilotLiveDecode (bytes)

/-- Keep the returned machine and the *actual* scrub prefix for either
return code. The earlier enrollment projection handled refusal only. -/
structure Clearing (w : XSt) (ie : Bool) (v : Scrub.S) : Prop where
  mapped : ∃ ok, Scrub.Mapped w 0x1003da ok (Scrub.cost ok)
  part : ∃ n, Scrub.run (Scrub.ram (bytes w)) (Scrub.live (bytes w)) n
    (Scrub.start 0x1003da w.r w.zf w.df ie) = some v

theorem Clearing.next {w ie u v} (a : Clearing w ie u)
    (one : Scrub.step (Scrub.ram (bytes w)) (Scrub.live (bytes w)) u = some v) : Clearing w ie v := by
  obtain ⟨k,r⟩ := a.part
  refine ⟨a.mapped,k+1,?_⟩
  rw [Scrub.run_add,r]
  change Scrub.run _ _ 1 u = _
  rw [Scrub.run,one]
  rfl

theorem Clearing.prefix_at {w ie u} (a : Clearing w ie u) :
    ∃ k, k ≤ 20524 ∧ Scrub.Prefix resident (bytes w) k u := by
  obtain ⟨k,r⟩ := a.part
  obtain ⟨ok,m⟩ := a.mapped
  obtain ⟨le,pre,_⟩ := m.every r
  exact ⟨k,Nat.le_trans le (by cases ok <;> decide),pre⟩

/-- CPU-only reference. The mixed path need not equal this representation:
the difference is recovered by installing live device-visible memory. -/
inductive Reached (x : XSt) (ie : Bool) (st d : Status) (f : Mask.Supply) : State → Prop where
  | before {n v} : Enroll.launch x ie st d n = some v → Reached x ie st d f (.before v)
  | active {ram h s n t} : Entry ram x h s → drive st d f n s = some t → t.pc ≠ 0x1003da →
      Enroll.Fabric.Fixed x t → Reached x ie st d f (.active t)
  | scrub {t w} : Enroll.Fabric.Fixed x t → Clearing (machine t) ie w → Reached x ie st d f (.scrub t w)

#print axioms Clearing.next
#print axioms Clearing.prefix_at
#print axioms Reached

end FormLang.Architecture.ServiceResidentWitnessElf.Done.Bus
