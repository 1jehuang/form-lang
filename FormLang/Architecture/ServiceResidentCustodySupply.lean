import FormLang.Architecture.ServiceResidentCustodyFull
import FormLang.Architecture.ServiceResidentCustodyEmpty

namespace FormLang.Architecture.ServiceResidentWitnessElf.Custody
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident
open Sys.KResident.Review (Book Exchange Approved start? start_iff view)
open Sys.KResident.Rate (Snapshot Record)
open Sys.KServiceRecovery (Job)
open ServiceResident
open ServiceResident.Grant (Verified offered)
open ServiceResident.Grant.Restart (Part Visit Lost Linked Audit replay Charged)
open ServiceResidentBus (Pulse ticks)
open Circulate (Row End)
open Roundtrip (Leg Result)
open ServiceResidentWipe

/-- A STOP-only forecast follows the real relay to OUT; it has no guest
row at which to start a Capture. -/
def Stopped (b : Visit) (tape : Stream.Trace) : Prop :=
  b.turns = [] ∧ tape.entries = [] ∧
    ∀ (ram : BootByteWalk.Bytes) (cpu : XSt) (plan : ServicePilotProbeBoot.Plan) (ie : Bool)
      (tail : Status) (irq : Mask.Supply), ∃ x q r replies,
        Startup.Run ram cpu plan x ∧
        Relay.execute x ie (fun _ => 0x21) (offered tape.input tail) irq q = some (r,replies) ∧
        Done.Bus.output x r = some (0xf4,Scrub.codeFor true) ∧ Done.cursor r = tape.input.length ∧
        Done.Bus.sent r = tape.output ∧ Bootstrap.Released x q r

/-- A single trace per boot, realizable with immediate UART and independent
startup, device and tail choices, in chronological order. -/
inductive Supplied : List Part → List Entry → Prop where
  | nil : Supplied [] []
  | boot {b : Visit} {tape ps es}
      (cast : Stream.predict? b.header (b.turns.map Exchange.data) [0,0] = some tape)
      (run : Stopped b tape ∨ Complete b tape) (rest : Supplied ps es) :
      Supplied (.boot b :: ps) (owned b.slot tape.entries ++ es)
  | gap {ps es} (g : Lost) (rest : Supplied ps es) : Supplied (.gap g :: ps) es

/-- All debits on abandoned paths, including a settled debit where the
guest never ran. A rejected or rolled-back reservation adds nothing. -/
def abandoned (p : Nat) (a : Snapshot) : List Part → List Job
  | [] => []
  | .boot b :: ps => abandoned p ((b.run a).getD a) ps
  | .gap g :: ps => (Grant.Restart.paid (g.action p a)).toList ++ abandoned p g.db ps

#print axioms Stopped
#print axioms Supplied
#print axioms abandoned

end FormLang.Architecture.ServiceResidentWitnessElf.Custody
