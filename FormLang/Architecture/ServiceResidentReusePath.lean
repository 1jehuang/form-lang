import FormLang.Architecture.ServiceResidentReuseVisit

namespace FormLang.Architecture.ServiceResident.Grant.Restart.Reuse
open Backend.X64 (XSt)
open ServiceResidentWitnessElf
open Sys.KResident Sys.KResident.Review
open Sys.KResident.Rate (Snapshot Record)
open ServiceResidentBus (Pulse ticks events)
open Hardware.ServiceDma (Reply)
open ServiceResidentDma (Event)
open ServicePilotLiveDecode (bytes)

open BootByteWalk renaming Bytes → Ram

/-- Each boot consumes its predecessor's actual terminal byte map. The CPU
and boot plan may change, as may the principal slot. A lost reservation has
no guest execution and leaves RAM, the plan index and the reply log alone. -/
inductive Path (p : Nat) (env : Nat → Plan) : Nat → Snapshot → Ram → List Part →
    Snapshot → Ram → List Reply → List Entry → Prop where
  | nil (i a ram) : Path p env i a ram [] a ram [] []
  | boot {i a b v ram mid ps z m rs us es fs}
      (first : One (env i) ram v a b mid rs es)
      (later : Path p env (i+1) b mid ps z m us fs) :
      Path p env i a ram (.boot v :: ps) z m (rs ++ us) (es ++ fs)
  | gap {i a b g ram ps z m rs es} (ok : Lost.run g p a = some b)
      (later : Path p env i b ram ps z m rs es) :
      Path p env i a ram (.gap g :: ps) z m rs es

theorem One.valid {w ram b a z m rs es} (o : One w ram b a z m rs es) : b.run a = some z := by
  obtain ⟨h,init,_,_,u,n,_,_,_,start,found,ok,_,last,_⟩ := o
  exact Visit.run_iff.mpr ⟨h,init,u,n,start,found,ok,last⟩

theorem One.output {w ram b a z m rs es} (o : One w ram b a z m rs es) :
    ServiceResidentWipe.Cleared m ∧ Outer.Trace ram w.actions m rs := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,r⟩ := o
  exact ⟨r.cleared,r.device⟩

#print axioms One.valid
#print axioms One.output

end FormLang.Architecture.ServiceResident.Grant.Restart.Reuse
