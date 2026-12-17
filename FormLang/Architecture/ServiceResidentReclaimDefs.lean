import FormLang.Architecture.ServiceResidentTransfer
import FormLang.Architecture.ServiceResidentReset

namespace FormLang.Architecture.ServiceResidentWitnessElf.Reclaim
open Backend.X64
open Dispatch.Low (Hit Stable touch)
open Gate (S)
open Packet (Code)
open ServiceResidentReset (address Stack Warm Written Scan Ready AtRet Clean)
/-- The two ranges of the linked controller executing after the guest returns.
The callee is below the controller and is checked separately. -/
structure Text (m : Prime.Mem) : Prop where
  caller : ServiceLoader.block (Prime.image m) 0x11e713 77 = ServiceResidentReset.wrapper.data.toList
  loop : ServiceLoader.block (Prime.image m) 0x11e760 36 = ServiceResidentReset.loopBytes.data.toList

inductive Op where
  | pointer | count | saveAX | saveDX | call | mode | index | ax | dx | jump
  | inc | limit | done | test | back | fail | stop
  deriving DecidableEq, Repr

/-- Stack and data reads and writes in the wrapper. No assumption about
whether the next word passes the test. -/
def Permit (x : XSt) : Op → Prop
  | .pointer => Hit x.m (x.r RSP+24) false
  | .saveAX => Hit x.m (x.r RSP+16) true
  | .saveDX => Hit x.m (x.r RSP+8) true
  | .call => Hit x.m (x.r RSP-8) true
  | .mode => Hit x.m (x.r RSP+39) false
  | .index => Hit x.m (x.r RSP+40) false
  | .ax => Hit x.m (x.r RSP+16) false
  | .dx => Hit x.m (x.r RSP+8) false
  | .test => x.r 9 < 256 ∧ Hit x.m (address (x.r 9)) false
  | _ => True

/-- Stop the caller projection on entering form_reset, the answer check,
or the failure epilogue. None of their instructions are wrapper steps. -/
def exit (pc : Nat) := pc = 0x1006c0 ∨ pc = 0x11ea01 ∨ pc = 0x11e450

#print axioms Permit

end FormLang.Architecture.ServiceResidentWitnessElf.Reclaim
