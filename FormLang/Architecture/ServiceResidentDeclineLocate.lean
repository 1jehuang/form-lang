import FormLang.Architecture.ServiceResidentDeclineFault

namespace FormLang.Architecture.ServiceResidentWitnessElf.Submit
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident hiding store
open Enroll (S Core machine point)
open ServiceResidentPacked (store write base place)

open Traffic (Walk Poll receive)
open ServiceResident.Raw (Follows Oversize)

private theorem splitByte {front rest pre tail : Bytes} {v : UInt8}
    (a : front ++ rest = pre ++ v::tail) :
    (∃ xs, pre = front ++ xs ∧ rest = xs ++ v::tail) ∨ ∃ ys, front = pre ++ v::ys := by
  rcases List.append_eq_append_iff.mp a with h | ⟨xs, h, e⟩
  · exact .inl h
  cases xs with
  | nil => exact .inl ⟨[], by simpa using h.symm, e.symm⟩
  | cons w ys =>
    obtain rfl := (List.cons.inj e).1
    exact .inr ⟨ys, h⟩

theorem locate {ps : List (Nat × Bytes)} {pre : Bytes} {v : UInt8} {tail : Bytes}
    (a : packets ps = pre ++ v::tail) :
    ∃ fs lane bs ts xs ys, ps = fs ++ (lane,bs)::ts ∧ pre = packets fs ++ xs ∧
      putPacket bs = xs ++ v::ys := by
  induction ps generalizing pre with
  | nil => simp [packets] at a
  | cons p ps ih =>
    change putPacket p.2 ++ packets ps = _ at a
    rcases splitByte a with ⟨us, h, e⟩ | ⟨ys, h⟩
    · obtain ⟨fs, lane, bs, ts, xs, ys, rfl, rfl, eq⟩ := ih e
      exact ⟨p::fs, lane, bs, ts, xs, ys, rfl, by rw [h]; exact (List.append_assoc ..).symm, eq⟩
    · exact ⟨[], p.1, p.2, ps, pre, ys, rfl, rfl, h⟩

theorem short {bs xs ys : Bytes} {v : UInt8} (le : bs.length ≤ 268)
    (a : putPacket bs = xs ++ v::ys) : Short xs := by
  unfold putPacket at a
  rcases splitByte a with ⟨us, h, e⟩ | ⟨zs, h⟩
  · refine .inr ⟨bs.length, us, le, ?_, h⟩
    rw [e, List.length_append, List.length_cons]
    omega
  · have len := congrArg List.length h
    rw [putLE_length, List.length_append, List.length_cons] at len
    exact .inl (by omega)

#print axioms locate
#print axioms short

end FormLang.Architecture.ServiceResidentWitnessElf.Submit
