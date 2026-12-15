import FormLang.Architecture.ServicePilotCutTx

namespace FormLang.Architecture.ServicePilotCutFront
open Sys.KService (Response)
open Sys.KServiceABI (Words)
open Sys.KServiceWindow (Window Packet)
open ServicePilotWireWindow (traffic Block)
open ServicePilotWirePoll (ops bytes hello ByteOp)
open ServicePilotWireStop (Refused)
open ServicePilotCutBytes (rxBytes)

private theorem boundary {front rest moved tail : List ByteOp} {bad : ByteOp}
    (eq : front ++ rest = moved ++ bad :: tail) :
    (∃ xs, front = moved ++ bad :: xs) ∨
    ∃ here, moved = front ++ here ∧ rest = here ++ bad :: tail := by
  rcases List.append_eq_append_iff.mp eq with h | ⟨ys,h,e⟩
  · exact .inr h
  cases ys with
  | nil => exact .inr ⟨[],by simp [h],e.symm⟩
  | cons y ys =>
    obtain ⟨rfl,_⟩ := List.cons.inj e
    exact .inl ⟨ys,h⟩

/-- A strict cut before the final blocks already determines a refusal. -/
theorem split {n : Nat} {w t : Words} {qs : List Packet} {rs : List (Nat × Response)}
    {last : List Block} {moved tail : List ByteOp} {bad : ByteOp}
    (win : Window w qs rs t) (bound : qs.length < n) (room : n ≤ w.slots.toNat)
    (credit : n ≤ w.aSlots.toNat) (small : w.aSlots.toNat ≤ 256)
    (eq : ServicePilotPollStop.plan (traffic w.aSlots.toNat qs rs ++ last) = moved ++ bad :: tail) :
    (∃ c, Refused n w (rxBytes moved) c ∧ c.paid <+: qs ∧
      ServicePilotCutRx.Location w qs moved bad c) ∨
    ∃ here, moved = bytes hello ++ (ops (traffic w.aSlots.toNat qs rs) ++ here) ∧
      ops last = here ++ bad :: tail := by
  change bytes hello ++ ops (_ ++ last) = _ at eq
  rw [show ∀ a b, ops (a ++ b) = ops a ++ ops b from fun _ _ => List.flatMap_append,
    ← List.append_assoc] at eq
  rcases boundary eq with ⟨xs,h⟩ | ⟨here,e,r⟩
  · left
    cases qs with
    | cons p ps =>
      obtain ⟨c,refused,paid,_,loc⟩ := ServicePilotCutRx.recover win
        (Nat.le_trans (Nat.le_of_lt bound) room) (Nat.le_trans (Nat.le_of_lt bound) credit) small
        (Nat.zero_lt_succ _) (tail := xs) h
      exact ⟨c,⟨Nat.lt_trans refused.1 bound,refused.2⟩,paid,loc⟩
    | nil =>
      simp only [traffic,show ops [] = [] from rfl,List.append_nil] at h
      have take : moved = (bytes hello).take moved.length := by rw [h,List.take_left]
      have len : (bytes hello).length = 5 := rfl
      rw [h,List.length_append,List.length_cons] at len
      have mem : bad ∈ bytes hello := by rw [h]; simp
      rw [hello,bytes,List.mem_map] at mem
      obtain ⟨b,_,rfl⟩ := mem
      have g := ServicePilotCutRx.greeting w bound moved.length
      rw [← take] at g
      exact ⟨_,g,⟨[],rfl⟩,.inl ⟨_,take,by omega,rfl,rfl⟩⟩
  · exact .inr ⟨here,by rw [e,List.append_assoc],r⟩

end FormLang.Architecture.ServicePilotCutFront
