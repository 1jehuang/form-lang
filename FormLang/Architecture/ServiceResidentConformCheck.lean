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
/-- The finite comparison touches no data outside the common prefix. -/
def overlap (d : Status) (i limit : Nat) (input : List UInt8) : Bool :=
  (List.range (min input.length (limit - i))).all fun k => input[k]? == some (d (i+k))

theorem overlap_iff {d i limit input} : overlap d i limit input = true ↔
    Agrees d i limit input := by
  simp only [overlap, Agrees, List.all_eq_true, List.mem_range, beq_iff_eq]
  constructor
  · exact fun h k hk hl => h k (by omega)
  · exact fun h k hk => h k (by omega) (by omega)

#print axioms overlap
#print axioms overlap_iff

end FormLang.Architecture.ServiceResidentWitnessElf.Conform
