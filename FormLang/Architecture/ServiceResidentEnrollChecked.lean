import FormLang.Architecture.ServiceResidentEnrollComplete
import FormLang.Architecture.ServiceResidentEnrollLinked
import FormLang.Architecture.ServiceResidentEnrollImmediate

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)

open ServiceResident ServiceResident.Raw

/-- Normal approved traffic has the earliest possible header clock for
its exact number of enabled lanes, independently of unread tape bytes. -/
theorem approved {ram cpu plan x p h m xs u n bs t tail j ops tag}
    (boot : Startup.Run ram cpu plan x) (set : Prime.Setup x p)
    (verified : Grant.Verified h m xs u n bs t)
    (front : Nonce.Linked x p (fun _ => 0x21) (Grant.offered t.input tail) j ops tag) :
    ∃ v, Started ram x (fun _ => 0x21) (Grant.offered t.input tail) h v ∧
      v.reads = 30 + 16*h.accounts.length ∧ price v.reads h = 1960 + 234*h.accounts.length := by
  obtain ⟨i,g,r,read,prior⟩ := Nonce.approved_result boot set verified front
  obtain ⟨valid,input⟩ := Nonce.offer verified tail
  have w := immediate valid
  have src := follows valid input
  obtain ⟨k,v,a⟩ := execute boot set read (.inl valid) w src
  refine ⟨v,passed valid read (by decide) (by decide) prior w src a,a.count.1,?_⟩
  rw [a.count.1,price]
  omega

/-- A checked forecast runs to completion in the projected first-ready
case, including STOP. The first batch uses the exact header state from the
CALL timeline. No second controller initialization is required. -/
theorem checked {ram cpu plan x p h m xs u n bs t}
    (boot : Startup.Run ram cpu plan x) (set : Prime.Setup x p)
    (verified : Grant.Verified h m xs u n bs t)
    (f : Controller.Inputs) (tail : Status) :
    let d := Grant.offered t.input tail
    let j := t.input.length + t.output.length
    Receipt ram x f (fun _ => 0x21) d (bs.length+1) j (Traffic.schedule h bs) .stopped ∧
    ∃ v rs y k, Started ram x (fun _ => 0x21) d h v ∧ v.reads = 30 + 16*h.accounts.length ∧
      price v.reads h = 1960 + 234*h.accounts.length ∧
      v.reads ≤ j ∧ (∃ rest, Traffic.schedule h bs = opening h ++ rest) ∧
      Complete ram x f h bs t u n (fun _ => 0x21) j v rs y k := by
  have r := Grant.ready_receipt boot.armed verified.run (Nat.lt_succ_self _) f tail
  have front := Nonce.linked boot set r
  obtain ⟨v,a,reads,steps⟩ := approved boot set verified front
  obtain ⟨rs,y,k,run⟩ := complete a.installed verified f (Traffic.immediate verified.run)
  refine ⟨r,v,rs,y,k,a,reads,steps,?_⟩
  rcases linked boot set r front with ⟨_,_,bad⟩ | ⟨g,w,rest,b,le,eq,_⟩
  · exact (bad.not_started a).elim
  obtain ⟨rfl,rfl⟩ := a.unique b
  exact ⟨le,⟨rest,eq⟩,run⟩

#print axioms approved
#print axioms checked

end FormLang.Architecture.ServiceResidentWitnessElf.Enroll
