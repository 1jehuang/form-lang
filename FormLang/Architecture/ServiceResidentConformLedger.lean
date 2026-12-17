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
open ServiceResident.Grant
open Sys.KResident (owned)

/-- Per-owner posting for a prefix of the fixed 64-bit resident projection. -/
theorem posted {input output h bs es u i a xs z done} (l : Lane h bs i a xs z)
    (s : Sys.KResident.Session input output h bs es u) (cut : ∃ tail, es = done ++ tail) :
    Posting i a xs z done := by
  have c := chain l.steps l.live
  rw [l.start] at c
  have wire := l.sent
  rw [← owners s i] at wire
  obtain ⟨_, rest, jobs, m⟩ := covered s.history c wire
  obtain ⟨more, eq⟩ := cut
  rw [← l.start, eq, owned, List.filter_append] at m
  obtain ⟨paid, later, split, matched⟩ := m.cut
  exact posting l.steps (rest := later ++ rest) (by rw [jobs, split, List.append_assoc]) matched

theorem entries {h : Header} {actual es n t m w}
    (left : Sys.KResident.History 0 (bank h.accounts) actual n t)
    (right : Sys.KResident.History 0 (bank h.accounts) es m w)
    (cut : ∃ tail, es.map Entry.frame = actual.map Entry.frame ++ tail) :
    ∃ tail, es = actual ++ tail := by
  obtain ⟨tail, eq⟩ := cut
  have split := List.take_append_drop actual.length es
  rw [← split] at right
  obtain ⟨_, pre, _⟩ := right.split
  refine ⟨es.drop actual.length, ?_⟩
  have frames : (es.take actual.length).map Entry.frame = actual.map Entry.frame := by
    rw [List.map_take, eq, ← List.length_map (f := Entry.frame) (as := actual),
      List.take_left]
  rw [(Bootstrap.same_history pre left frames).1] at split
  exact split.symm

#print axioms posted
#print axioms entries
end FormLang.Architecture.ServiceResidentWitnessElf.Conform
