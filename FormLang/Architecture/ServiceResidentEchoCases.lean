import FormLang.Architecture.ServiceResidentEchoPlan

namespace FormLang.Architecture.ServiceResidentWitnessElf.Echo
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)
open ServiceResident.Raw (Follows window)

/-- A failed plan consumes a matched prefix and one short or mismatched field. -/
theorem Plan.failed {st d v ws i r j l n} (p : Plan st d v ws i r j l false n) :
    ∃ pre w post h ok bs k, ws = pre ++ w :: post ∧
      Follows d r (Traffic.receive (record v pre)) ∧
      Traffic.Walk st i (Traffic.receive (record v pre)) h true (Traffic.receive (record v pre)) ∧
      Part w st d h (r+width pre) j ok bs k ∧ l = r+width pre+bs.length ∧
      ((ok = false ∧ bs.length < w.size) ∨
       (ok = true ∧ bs = window d (r+width pre) w.size ∧ bs ≠ w.want v)) := by
  generalize he : false = pass at p
  induction p with
  | done => contradiction
  | @stop w ws i r j ok bs n a bad =>
    refine ⟨[], w, ws, i, ok, bs, n, rfl, rfl, .done _, a, rfl, ?_⟩
    cases ok with
    | false => exact .inl ⟨rfl, Nat.lt_of_le_of_ne (Part.size a).1 fun eq =>
        Bool.false_ne_true ((Part.size a).2.mpr eq)⟩
    | true => exact .inr ⟨rfl, Charge.full a, fun eq => bad ⟨rfl, eq⟩⟩
  | @move w ws i r h j l pass n k a _ ih =>
    obtain ⟨pre, x, post, t, ok, bs, m, rfl, src, walk, rest⟩ := ih he
    have front := window_src d r w.size
    have step := Charge.walk a
    rw [← Charge.full a] at front step
    have both := front.append (b := Traffic.receive (record v pre)) (by
      simpa [Traffic.receive_stream, Field.length] using src)
    refine ⟨w :: pre, x, post, t, ok, bs, m, rfl, ?_, ?_, ?_⟩
    · simpa only [record, List.flatMap_cons, Traffic.receive, List.map_append] using both
    · simpa only [record, List.flatMap_cons, Traffic.receive, List.map_append] using step.append walk
    · simpa [width, Nat.add_assoc] using rest

#print axioms Plan.failed

end FormLang.Architecture.ServiceResidentWitnessElf.Echo
