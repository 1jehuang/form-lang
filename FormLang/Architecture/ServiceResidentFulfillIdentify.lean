import FormLang.Architecture.ServiceResidentFulfillPacket

namespace FormLang.Architecture.ServiceResidentWitnessElf.Fulfill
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
open ServiceResident.Grant (Verified offered)
open Sys.KResident.Review (Book Exchange view)
open ServiceResident.Raw (Follows)
open Traffic (Op Walk Poll schedule stream send receive exchange advance rounds)
open Circulate (BatchRun Chain)
open Roundtrip (Ready Admit Arrive)

variable {ram : BootByteWalk.Bytes} {x : XSt} {st d : Status}
variable {h : Header} {b : Batch} {s y v : S} {i j k n : Nat}

theorem identify {bal : Bank} {c : Batch} (loaded : Refill.Loaded ram x h i n bal s st d c k y v)
    (expected : Submit.ReadyRows h s.bp st d s.reads s.rx j b) :
    c = b ∧ v.reads = j ∧ v.rx = s.rx + (Submit.packets b.packets).length := by
  have left := loaded.input.2.2.2
  have right := expected.2.2.2
  simp only [Follows, Traffic.receive_stream, Bool.false_eq_true, ↓reduceIte] at left right
  have agree : Conform.Agrees d s.rx (s.rx + (Submit.packets c.packets).length)
      (Submit.packets b.packets) := by
    intro r hr _
    rw [right]
    simp [ServiceResident.Raw.window, hr]
  obtain ⟨xs, ys, same⟩ := Conform.common agree left.symm (Nat.le_refl _)
  have bytes : c.bytes ++ xs = b.bytes ++ ys := by
    change (Sys.KResident.putLE 2 c.mask ++ Submit.packets c.packets) ++ xs =
      (Sys.KResident.putLE 2 b.mask ++ Submit.packets b.packets) ++ ys
    rw [loaded.input.2.1, expected.2.1, List.append_assoc, List.append_assoc, same]
  have parse := readBatch_iff.mpr ⟨loaded.input.1, bytes.symm⟩
  rw [readBatch_iff.mpr ⟨expected.1, rfl⟩] at parse
  have eq := congrArg Prod.fst (Option.some.inj parse.symm)
  change c = b at eq
  subst c
  exact ⟨rfl, loaded.scan.reads.1.trans (loaded.input.2.2.1.unique expected.2.2.1).1,
    loaded.scan.reads.2.1⟩

#print axioms identify

end FormLang.Architecture.ServiceResidentWitnessElf.Fulfill
