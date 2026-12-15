import FormLang.Architecture.ServiceResidentTrafficOrder

namespace FormLang.Architecture.ServiceResident.Abort
open Sys.KResident ServiceResidentWitnessElf.Traffic

/-- Locate a distinguished operation inside its reply and ticket echo. -/
theorem segment {nonce : Nat} {es : List Entry} {xs : List Op} {op : Op} {ys : List Op}
    (eq : exchange nonce es = xs ++ op::ys) :
    ∃ pre e post here rest, es = pre ++ e::post ∧ xs = exchange nonce pre ++ here ∧
      send (e.bytes nonce) ++ receive (e.ack nonce) = here ++ op::rest ∧
      ys = rest ++ exchange nonce post := by
  induction es generalizing xs with
  | nil => simp [exchange] at eq
  | cons a es ih =>
    let block := send (a.bytes nonce) ++ receive (a.ack nonce)
    change block ++ exchange nonce es = xs ++ op::ys at eq
    have split : (∃ t, xs = block ++ t ∧ exchange nonce es = t ++ op::ys) ∨
        (∃ rest, block = xs ++ op::rest ∧ ys = rest ++ exchange nonce es) := by
      rcases List.append_eq_append_iff.mp eq with h | ⟨t, hb, ht⟩
      · exact .inl h
      · cases t with
        | nil => exact .inl ⟨[], by simpa using hb.symm, ht.symm⟩
        | cons b rest =>
          obtain ⟨rfl, hr⟩ := List.cons.inj ht
          exact .inr ⟨rest, hb, hr⟩
    rcases split with ⟨t, hx, ht⟩ | ⟨rest, hb, hr⟩
    · obtain ⟨pre, e, post, here, rest, hp, he, hb, hr⟩ := ih ht
      refine ⟨a :: pre, e, post, here, rest, by rw [hp]; rfl, ?_, hb, hr⟩
      change xs = (block ++ exchange nonce pre) ++ here
      rw [List.append_assoc block, hx, he]
    · exact ⟨[], a, es, xs, rest, rfl, rfl, hb, hr⟩

theorem size (nonce : Nat) (es : List Entry) : (exchange nonce es).length = 52*es.length := by
  obtain ⟨rx, tx, _⟩ := exchange_exact nonce es
  obtain ⟨ha, hb⟩ := entries_length es nonce
  rw [ServiceResidentWitnessElf.Traffic.length, rx, tx, ha, hb]
  omega

theorem ordinal {nonce : Nat} {pre : List Entry} {here : List Op} (lt : here.length < 52) :
    (exchange nonce pre ++ here).length / 52 = pre.length ∧
    (exchange nonce pre ++ here).length % 52 = here.length := by
  rw [List.length_append, size]
  omega

end FormLang.Architecture.ServiceResident.Abort
