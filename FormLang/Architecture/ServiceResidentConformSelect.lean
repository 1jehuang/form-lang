import FormLang.Architecture.ServiceResidentConformInput
import FormLang.Architecture.ServiceResidentConformVacant

namespace FormLang.Architecture.ServiceResidentWitnessElf.Conform
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Sys.KResident (Header Batch Entry)
open Circulate (Row End invoice)
open Roundtrip (Port Turn Session Safe Final Leg Result)
open ServiceResidentBus (Pulse ticks)
open Bootstrap (Source log Endpoint Released)
open ServiceResidentWipe
open Sys.KResident (Dialogue play readBatch readBatch_iff readHeader readHeader_iff bank)
open Sys.KServiceSession (Frame)
open Sys.KService (Bank)

private theorem selected {x y m c} (p : Scheduler.Pick x y m c) :
    c.output.mem Sys.Kernel.CUR = Sys.Kernel.rec c.owner := by
  obtain ⟨_, ret, guard, eq, _⟩ := p.call
  rw [← ret.cur, ← eq]
  have := guard.base
  have := guard.align
  unfold Scheduler.owner Sys.Kernel.rec Sys.Kernel.TT
  omega

/-- At NEXT the cursor names the last acknowledged owner, or the incoming slot for an empty run. -/
theorem landed {ram x h f st d n bank es first cpu io rows out}
    (p : Circulate.Chain ram x h f st d n bank es first cpu io rows out) {i j y w}
    (ring : Scheduler.Active cpu (Sys.Kernel.rec i) (cpu.r 13))
    (endAt : out = .next j y w) : j = (rows.map fun r => r.entry.frame.owner).getLastD i := by
  induction p generalizing i with
  | done b lt v =>
    cases endAt
    exact vacant_cursor b lt v ring
  | full | refused => cases endAt
  | @more n s e es first u io c y a k z rest out attempt _ ih =>
    have pick := attempt.scan.pick
    have table := pick.after
    rw [selected pick, attempt.owner, ← pick.mask] at table
    have next := Circulate.active attempt.job attempt.exchange attempt.small table
    have mask := (attempt.job.endpoint attempt.exchange attempt.small).1
    rw [List.map_cons, List.getLastD_cons]
    apply ih _ endAt
    change Scheduler.Active _ _ z.mask
    rw [mask]
    exact next

#print axioms landed
end FormLang.Architecture.ServiceResidentWitnessElf.Conform
