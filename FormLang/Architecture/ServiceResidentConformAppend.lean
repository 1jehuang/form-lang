import FormLang.Architecture.ServiceResidentConformAlign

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
variable {h : Header} {p r : Port} {rows : List Row} {u : Sys.KResident.State}
variable {b : Batch} {d : Status} {next sent : List UInt8} {later actual : List Entry}
variable {dst : Result}

/-- The assignment for the last (possibly short) leg must not lose the
fully acknowledged entries on its left. Absolute input lengths compose
at the same boundary. -/
theorem Matches.prepend {i j : Nat} {front : List UInt8} {es fs : List Entry}
    (tail : Matches j next later actual dst)
    (frames : es.map Entry.frame = fs.map Entry.frame) (count : j = i + front.length) :
    Matches i (front ++ next) (es ++ later) (fs ++ actual) dst := by
  obtain ⟨more,prefixEq⟩ := tail.part
  refine ⟨⟨more, by rw [List.map_append, List.map_append, frames, prefixEq, List.append_assoc]⟩, ?_⟩
  intro t z yes
  obtain ⟨all,eq⟩ := tail.full yes
  exact ⟨by rw [List.map_append, List.map_append, frames, all],
    by rw [eq, count, List.length_append, Nat.add_assoc]⟩

theorem Moved.matches (step : Moved h p r rows u b d (rx dst) next)
    (tail : Aligned h r next sent later actual dst) :
    Matches p.io.rx (b.bytes ++ (play u b).acks h.nonce ++ next)
      ((play u b).entries ++ later) (rows.map Row.entry ++ actual) dst :=
  tail.toMatches.prepend step.frames (by rw [step.cursor, List.length_append, Nat.add_assoc])

/-- A live boot observed against an external complete dialogue. On
success all three streams coincide: bytes read, entries, and bytes sent.
On other outcomes there may be a strict suffix of unissued reservations. -/
structure Bound (input output : List UInt8) (planned actual : List Entry) (dst : Result) : Prop where
  issued : ∃ later, planned = actual ++ later
  complete : ∀ {t z}, dst = .exit true t z →
    planned = actual ∧ t.rx = input.length ∧ t.sent = output

#print axioms Matches.prepend
#print axioms Moved.matches
#print axioms Bound

end FormLang.Architecture.ServiceResidentWitnessElf.Conform
