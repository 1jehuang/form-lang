import FormLang.Architecture.ServiceResidentCustodyTurn
import FormLang.Architecture.ServiceResidentCustodyAppend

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
/-- Move the absolute input cursor only across fully acknowledged batches.
The last leg needs neither a completion premise nor a future data suffix. -/
theorem across {ram x h f st d irq p xs dst u input output bs es w}
    (s : Roundtrip.Session ram x h f st d irq p xs dst)
    (port : Conform.AtPort p u) (spec : Dialogue h u input output bs es w)
    (same : Conform.Agrees d p.io.rx (Conform.rx dst) input) :
    Positions h u p.io.rx (Conform.rx dst) input es (xs.flatMap Leg.rows) := by
  induction s generalizing u input output bs es with
  | nil => intro i row hit; simp at hit
  | last _ leg _ =>
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact within_turn leg port spec (Nat.le_refl _) same
  | more _ leg rest ih =>
    have before := within_turn leg port spec (Conform.session_rx rest) same
    obtain ⟨b,next,sent,tail,later,rfl,rfl,rfl,rfl,trace,step⟩ :=
      Conform.move leg port spec (Conform.session_rx rest) same
    have len := congrArg List.length step.frames.symm
    simp only [List.length_map] at len
    have after := ih step.port trace step.rest
    rw [step.cursor] at after
    rw [List.flatMap_cons]
    exact Positions.append (valid spec) len before after

#print axioms across

end FormLang.Architecture.ServiceResidentWitnessElf.Custody
