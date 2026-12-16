import FormLang.Architecture.ServiceResidentMaskWire

namespace FormLang.Architecture.ServiceResidentWitnessElf.Submit
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident hiding store
open Enroll (S Core machine point)
open ServiceResidentPacked (store write base place)
open ServiceResident.Raw ServiceResident.Grant

/-- The first batch's packets follow the header and two mask bytes on the offered tape. -/
theorem wire {input output h b bs es u} (a : Session input output h (b::bs) es u)
    (tail : Status) : b.Valid h h.start ∧ Follows (offered input tail) (h.bytes.length+2)
      (Traffic.receive (b.packets.flatMap fun p => putPacket p.2)) := by
  cases a with
  | run _ trace =>
    cases trace with
    | turn ok _ =>
      refine ⟨ok, ?_⟩
      simp only [Follows, Traffic.receive_stream, Bool.false_eq_true, ↓reduceIte]
      apply List.ext_getElem
      · rw [window_length]
      · intro k hk _
        simp [window, offered, Batch.bytes, List.append_assoc, Nat.add_assoc,
          List.getElem?_append_right, putLE_length, List.getElem?_append_left hk,
          List.getElem?_eq_getElem hk]

#print axioms wire
end FormLang.Architecture.ServiceResidentWitnessElf.Submit
