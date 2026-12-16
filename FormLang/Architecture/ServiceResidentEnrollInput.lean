import FormLang.Architecture.ServiceResidentRawIndex
import FormLang.Architecture.ServiceResidentNonceInput
import FormLang.Architecture.ServiceResidentAbortWork

/-! Cuts in the fixed 64-bit resident projection, without readiness assumptions. -/
namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open ServiceResident.Raw
open Traffic hiding window

theorem partition {st i j ok xs} {a b : List Op}
    (p : Walk st i (a ++ b) j ok xs) :
    (ok = false ∧ Walk st i a j false xs) ∨
    ∃ k zs, Walk st i a k true a ∧ Walk st k b j ok zs ∧ xs = a ++ zs := by
  induction a generalizing i xs with
  | nil => exact .inr ⟨i, xs, .done _, p, rfl⟩
  | cons op a ih =>
    rw [List.cons_append] at p
    cases p with
    | stop bad => exact .inl ⟨rfl, .stop bad⟩
    | move poll next =>
      rcases ih next with ⟨rfl, fail⟩ | ⟨k, zs, front, later, rfl⟩
      · exact .inl ⟨rfl, .move poll fail⟩
      · exact .inr ⟨k, zs, .move poll front, later, rfl⟩

theorem split_input {d i a b} (f : Follows d i (a ++ b)) :
    Follows d i a ∧ Follows d (i+(stream false a).length) b := by
  unfold Follows at f
  rw [stream_append, List.length_append] at f
  have cut (n m : Nat) : window d i (n+m) = window d i n ++ window d (i+n) m := by
    simp only [window, List.range_add, List.map_append, List.map_map, Function.comp_def,
      Nat.add_assoc]
  rw [cut] at f
  exact ⟨List.append_inj_left f (window_length _ _ _).symm,
    List.append_inj_right f (window_length _ _ _).symm⟩

theorem first_byte {d i b xs} (f : Follows d i (.rx b :: xs)) :
    d i = b ∧ Follows d (i+1) xs := by
  have h : b = d i ∧ Follows d (i+1) xs := by
    simpa [Follows, stream, Op.transmit, Op.byte, window, List.range_succ_eq_map,
      Function.comp_def, Nat.add_assoc, Nat.add_comm 1] using f
  exact ⟨h.1.symm, h.2⟩

theorem consumption {st i bs j ok ys d r} (p : Walk st i (receive bs) j ok ys)
    (f : Follows d r ys) :
    (if ok then ys.length = bs.length else ys.length < bs.length) ∧
    ys = receive (bs.take ys.length) ∧ bs.take ys.length = window d r ys.length := by
  have shifted : Follows (fun k => d (r+k)) 0 ys := by
    simpa [Follows, window] using f
  simpa [window] using Nonce.input p shifted

#print axioms partition
#print axioms split_input
#print axioms first_byte
#print axioms consumption

end FormLang.Architecture.ServiceResidentWitnessElf.Enroll
