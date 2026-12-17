import FormLang.Architecture.ServiceResidentConformInput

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

theorem portion {ram x h f i n a s st d b j y v rows out}
    (r : Circulate.BatchRun ram x h f i n a s st d b j y v rows out)
    {u : Sys.KResident.State} (idx : i = u.cursor) :
    ∃ fs, (play u b).entries.map Entry.frame = (rows.map Row.entry).map Entry.frame ++ fs := by
  refine ⟨((play (Repeat.snapshot i n a) b).entries.drop rows.length).map Entry.frame, ?_⟩
  rw [r.path.prefix.1, ← List.map_append, List.take_append_drop,
    Sys.KResident.play_frames, Sys.KResident.play_frames, idx]
  rfl

theorem entire {ram x h f i n a s st d b j y v rows out}
    (r : Circulate.BatchRun ram x h f i n a s st d b j y v rows out)
    {u : Sys.KResident.State} (idx : i = u.cursor) {l z io} (e : out = .next l z io) :
    (play u b).entries.map Entry.frame = (rows.map Row.entry).map Entry.frame := by
  rw [r.path.prefix.1, r.path.volume.2.1 l z io e, List.take_length,
    Sys.KResident.play_frames, Sys.KResident.play_frames, idx]
  rfl

#print axioms portion
#print axioms entire

end FormLang.Architecture.ServiceResidentWitnessElf.Conform
