import FormLang.Architecture.ServiceResidentEnrollChain
import FormLang.Architecture.ServiceResidentEnrollStable
import FormLang.Architecture.ServiceResidentEnrollPrior
import FormLang.Architecture.ServiceResidentEnrollFirst
import FormLang.Architecture.ServiceResidentEnrollClean
import FormLang.Architecture.ServiceResidentEnrollExecute

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)

open ServiceResidentWipe
open ServicePilotLiveDecode (bytes)

variable {x : XSt} {p : Prime.S} {st d : Status} {ie : Bool} {n k : Nat} {v : S}

theorem timeline {t} (path : launch x ie st d n = some t) (out : Done t) :
    Timeline x ie st d n t := by
  obtain ⟨fuel,past,cuts⟩ := first path out
  refine ⟨path,out,fuel,past,?_⟩
  intro a le
  obtain ⟨m,h,r,f⟩ := cuts a le
  obtain ⟨lo,hi,_⟩ := stable r
  exact ⟨m,h,r,f,lo,hi,(stable h).2.2⟩

/-- The nonce CMP's successor is already the stack allocation site. -/
theorem continued {r : Nonce.S}
    (prior : Nonce.Timeline x ie st d n (.intake p r)) (pc : r.pc = 0x11e265)
    (run : run st d k (start r) = some v) :
    launch x ie st d (n+k) = some (hand ie v) := by
  have h := prior_run prior.actual
  have eq : enter (.intake p r) = hand ie (start r) := by simp [enter,hand,start,pc]
  rw [eq] at h
  exact link h (header_run run)

theorem accepted (path : launch x ie st d n = some (hand ie v)) (pc : v.pc = 0x11e428) :
    Timeline x ie st d n (.header v) := by
  rw [show hand ie v = .header v by simp [hand,pc]] at path
  exact timeline path pc

/-- Only the failure branch crosses the RET and runs the scrub here. -/
theorem rejected (path : launch x ie st d n = some (hand ie v)) (bad : Refused x p v) :
    let last := Scrub.final resident (machine v).r false
    let m := bytes (machine v)
    Timeline x ie st d (n+20523) (.refusal v last) ∧ last.out = some (0xf4,0x11) ∧
      Scrub.ram m last.stores = wipe resident m ∧ Cleared (Scrub.ram m last.stores) := by
  obtain ⟨run,out,ram,zero⟩ := cleaned (x := x) (ie := ie) (st := st) (d := d) bad.pc bad.scrub
  refine ⟨timeline (link path run) ?_,out,ram,zero⟩
  intro no
  exact Option.some_ne_none _ (out.symm.trans no)

#print axioms timeline
#print axioms continued
#print axioms accepted
#print axioms rejected

end FormLang.Architecture.ServiceResidentWitnessElf.Enroll
