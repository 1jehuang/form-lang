import FormLang.Architecture.ServiceResidentOuterTerminal

namespace FormLang.Architecture.ServiceResidentWitnessElf.Outer
open Backend.X64 (XSt)
open ServiceResidentDma (reserved)
open ServicePilotLiveDecode (bytes)
open BootByteWalk (Bytes)

open ServiceResidentDma (Event)
open Hardware.ServiceDma (Reply)
open ServiceResidentBus

/-- Entry to terminal execution, relative to the entire device history
since boot. The controller segment between the two windows is projected
and has no external memory requests of its own. -/
structure Post (ram : Bytes) (p : List Event) (rs : List Reply) (w : XSt)
    (pc : Nat) (c : Bool) (k : Nat) : Prop extends ServiceResidentBus.Certified w pc c k where
  exterior : Trace ram p (bytes w) rs

variable {ram : Bytes} {p : List Event} {rs : List Reply} {w : XSt} {pc k : Nat} {c : Bool}

theorem Post.cut (a : Post ram p rs w pc c k) {ie f q u m us}
    (run : executeAt w pc ie f q = some (u,m,us)) :
    Frame w k q u m us ∧ Trace ram (p ++ events q) m (rs ++ us) :=
  a.exterior.terminal a.toCertified run

theorem Post.complete (a : Post ram p rs w pc c k) (ie : Bool) (q : List Pulse)
    (done : ticks q = k) :
    ∃ m us, executeAt w pc ie faithful q = some (ServiceResidentWipe.Scrub.final resident w.r c,m,us) ∧
      ServiceResidentWipe.Cleared m ∧ Trace ram (p ++ events q) m (rs ++ us) :=
  a.exterior.complete a.toCertified ie q done

#print axioms Post.cut
#print axioms Post.complete

end FormLang.Architecture.ServiceResidentWitnessElf.Outer
