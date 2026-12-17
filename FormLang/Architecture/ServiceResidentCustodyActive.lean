import FormLang.Architecture.ServiceResidentCustodyWitness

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

/-- Indexed guest execution in the fixed 64-bit projection of this boot. -/
theorem Live.work {b c i row req} (r : Live b c)
    (hit : (Fence.published c.rows c.legs)[i]? = some row)
    (job : ServiceResidentCalls.work row.entry = some req) :
    Rejoin.Execution c.ram c.origin c.header c.f c.st c.data c.pulses c.replies i row req := by
  have jobs : Interrupt.Contract c.ram c.origin :=
    fun actual run atRow => Interrupt.atIndex (Fence.contract r.startup) actual run atRow
  exact Rejoin.protect (Weave.protect (Expiration.protect jobs)) r.active r.path hit job

#print axioms Live.work

end FormLang.Architecture.ServiceResidentWitnessElf.Custody
