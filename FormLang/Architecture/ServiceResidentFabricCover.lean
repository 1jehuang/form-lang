import FormLang.Architecture.ServiceResidentFabricPhase
import FormLang.Architecture.ServiceResidentEnrollLinked
import FormLang.Architecture.ServiceResidentRawRun

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll.Fabric
open Backend.X64
open ServicePilotWirePoll (Status)
open ServiceResidentWipe ServiceResidentBus
open BootByteWalk (Bytes)
open Nonce.Shared (backing fill blend)

variable {ram cpu plan x ie st d n p r}

private theorem same {k v} (a : Nonce.launch x ie st d n = some (.intake p r))
    (pc : r.pc = 0x11e265) (b : Nonce.Timeline x ie st d k v) :
    v = .intake p r := by
  have eq : n = k := (b.exact n).mp ⟨_,a,pc⟩
  subst k
  exact Option.some.inj (b.actual.symm.trans a)

/-- The remaining access certificate comes from a zero-turn receipt.
Its nonce endpoint must be this very cut, by the first-completion law.
No guest or later readiness hypothesis enters this argument. -/
theorem remaining (boot : Startup.Run ram cpu plan x)
    (a : Nonce.launch x ie st d n = some (.intake p r)) (pc : r.pc = 0x11e265) :
    Remaining st d (start r) := by
  let f : Controller.Inputs := fun _ =>
    ⟨⟨fun _ => 0,0,0,0,0,0,0,0,fun _ => 0,0,0,0⟩,fun _ => 0,fun _ => .quiet⟩
  obtain ⟨j,xs,tag,rct⟩ := ServiceResident.Raw.run boot.armed f st d 0 (by decide)
  have set := Prime.setup boot
  rcases Nonce.linked boot set rct with ⟨u,_,_,_,clock⟩ | ⟨i,b,z,ok,ys,u,v,rep⟩
  · cases same a pc (clock ie)
  by_cases bad : ok = false ∨ z = 0
  · have endAt := same a pc (rep.all ie)
    rw [Nonce.terminal,ite_eq_left (rep.read.back bad).1] at endAt
    contradiction
  obtain ⟨pass,nz⟩ := not_or.mp bad
  have yes : ok = true := by simpa using pass
  subst ok
  have eq := same a pc ((nonce_cut rep nz).2.2 ie)
  cases eq
  obtain ⟨h,k,got,ops,g,_,read,w,src,_⟩ := Enroll.split rct rep nz
  obtain ⟨fuel,t,path⟩ := Enroll.execute boot set read g w src
  refine ⟨_,_,path.trace,?_⟩
  by_cases fail : got = false ∨ h.enabled = 0
  · have stop := (path.reject fail).2
    exact .inr ⟨stop.pc,stop.scrub.toMapped⟩
  obtain ⟨y,on⟩ := not_or.mp fail
  exact .inl (path.success (by simpa using y) on).2.2.2.pc

#print axioms remaining

end FormLang.Architecture.ServiceResidentWitnessElf.Enroll.Fabric
