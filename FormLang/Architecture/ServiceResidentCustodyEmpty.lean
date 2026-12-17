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
open Roundtrip (Leg Result)
open ServiceResidentWipe

private theorem noEntries {i o h es u} (s : Sys.KResident.Session i o h [] es u) : es = [] := by
  cases s with
  | run _ trace => cases trace; rfl

theorem empty {b : Visit} {h m w n tape ram cpu plan x}
    (v : Verified h m b.turns w n [] tape) (boot : Startup.Run ram cpu plan x) (ie : Bool)
    (tail : Status) (irq : Mask.Supply) :
    b.turns = [] ∧ tape.entries = [] ∧ ∃ q r replies,
      Relay.execute x ie (fun _ => 0x21) (offered tape.input tail) irq q = some (r,replies) ∧
      Done.Bus.output x r = some (0xf4,Scrub.codeFor true) ∧ Done.cursor r = tape.input.length ∧
      Done.Bus.sent r = tape.output ∧ Bootstrap.Released x q r := by
  refine ⟨by simpa using v.order, noEntries v.run, ?_⟩
  obtain ⟨k, _, deliver⟩ := (Fulfill.guarantee boot v).ready tail irq
  obtain ⟨r, run, _, reached⟩ := (deliver ie).2 _ (Relay.count k)
  rw [Fulfill.Reached] at reached
  exact ⟨_, r, _, run, reached.1, reached.2.2⟩

#print axioms empty

end FormLang.Architecture.ServiceResidentWitnessElf.Custody
