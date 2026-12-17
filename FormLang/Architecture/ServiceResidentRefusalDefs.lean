import FormLang.Architecture.ServiceResidentEcho

namespace FormLang.Architecture.ServiceResidentWitnessElf.Refusal
open Backend.X64
open ServicePilotLiveDecode (bytes)
open ServicePilotWirePoll (Status)
open ServiceResidentWipe
open Sys.KResident (Entry)
open Packet (Code)
/-- The live caller frame and two cleanup code windows, with the failure
return value still available in R14. No reset to a boot snapshot. -/
structure Anchor (origin x : XSt) : Prop where
  saved : Prologue.Saved origin x
  text : ServiceResidentWipe.Scrub.Text (bytes x)
  zero : x.r 14 = 0

/-- Sufficient state at a wire failure. Page readiness is for the very
memory that will be read back, not the entry memory before the issue. -/
structure Armed (origin x : XSt) : Prop extends Anchor origin x where
  code : Code x.m.mem
  sp : x.r RSP = 0x11af90
  pages : ServiceResidentPages.Ready resident (bytes x)

#print axioms Anchor
#print axioms Armed

end FormLang.Architecture.ServiceResidentWitnessElf.Refusal
