import FormLang.Architecture.ServiceResidentEchoSaturate
import FormLang.Architecture.ServiceResidentEchoAccept

namespace FormLang.Architecture.ServiceResidentWitnessElf.Echo
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)
open ServiceResident.Raw (Follows window)

private theorem matching {c d r} (w : Field) {i : Nat} (start : i % 1000000 = 0)
    (src : Follows d r (Traffic.receive (w.want c))) :
    Part w slow d i r (i + 1000000 * w.size) true (w.want c)
      ((if w.reader = .nonce then 8000006 else 8000008) * w.size) := by
  have tape : w.want c = window d r w.size := by
    simpa only [Follows, Traffic.receive_stream, Bool.false_eq_true, ↓reduceIte,
      Field.length] using src
  unfold Part
  rw [← tape]
  simpa only [Field.length] using saturated w.reader (w.want c) start

private theorem front {c d r ws pass k}
    (src : Follows d r (Traffic.receive (record c (.nonce :: .number :: ws))))
    (tail : Follows d (r+16) (Traffic.receive (record c ws)) →
      Plan slow d c [.owner] 16000000 (r+16) 17000000 (r+17) pass k) :
    Plan slow d c fields 0 r 17000000 (r+17) pass (64000053 + (64000086 + k)) := by
  obtain ⟨a, rest⟩ := Submit.field_split (xs := Field.nonce.want c)
    (ys := record c (.number :: ws)) src
  rw [Field.length] at rest
  obtain ⟨b, last⟩ := Submit.field_split (xs := Field.number.want c) (ys := record c ws) rest
  rw [Field.length] at last
  exact .move (matching .nonce (i := 0) rfl a)
    (.move (matching .number (i := 8000000) rfl b) (tail last))

theorem slowest {c d r} (src : Follows d r (Traffic.receive (record c fields))) :
    Plan slow d c fields 0 r 17000000 (r+17) true 136000175 := by
  refine front (ws := [.owner]) (k := 8000036) src fun last => ?_
  exact .move (matching .owner (c := c) (i := 16000000) rfl last) (.done _ _)

theorem wrong {c d r} (src : Follows d r (Traffic.receive (record c [.nonce,.number])))
    (err : d (r+16) ≠ c.bp.toUInt8) :
    Plan slow d c fields 0 r 17000000 (r+17) false 136000169 := by
  refine front (ws := []) (k := 8000030) src fun _ => ?_
  have one (i r : Nat) (h : i % 1000000 = 0) :
      Part .owner slow d i r (i+1000000) true [d r] 8000008 := by
    unfold Part
    rw [show window d r Field.owner.size = [d r] by rfl]
    exact saturated .sub [d r] h
  have p := one 16000000 (r+16) rfl
  exact .stop p fun h => err (List.cons.inj h.2).1

#print axioms slowest
#print axioms wrong

end FormLang.Architecture.ServiceResidentWitnessElf.Echo
