import FormLang.Architecture.ServiceResidentFabricCut

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll.Fabric
open Backend.X64
open ServicePilotWirePoll (Status)
open ServiceResidentWipe ServiceResidentBus
open BootByteWalk (Bytes)
open Nonce.Shared (backing fill blend)

theorem cleaned_install (x : XSt) (m : Bytes) (v : State) :
    (install m v).cleaned x = (v.cleaned x).map (fun z => (backing m z.1, z.2)) := by
  rcases v with (((_ | _ | _) | _ | _) | _ | _) <;> rfl

theorem cleaned_source {x v w s} (a : State.cleaned x v = some (w,s)) :
    source v = ServicePilotLiveDecode.bytes w ∧ erased v = s.stores := by
  rcases v with (((_ | _ | _) | _ | _) | _ | _) <;>
    simp only [State.cleaned, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at a <;>
    obtain ⟨rfl, rfl⟩ := a <;> exact ⟨rfl, rfl⟩

theorem saved {x w} (h : ServiceResident.Callee x w) (m : Bytes) :
    ServiceResident.Callee x (backing m w) :=
  ⟨h.sp, h.rbx, h.rbp, h.r12, h.r13, h.r14, h.r15⟩

#print axioms cleaned_install
#print axioms cleaned_source
#print axioms saved

end FormLang.Architecture.ServiceResidentWitnessElf.Enroll.Fabric
