import FormLang.Sys.KResidentOffer

namespace FormLang.Architecture.ServiceResident.Raw
open Sys.KResident

private theorem word (w : Nat) {bs : Bytes} (room : w ≤ bs.length) :
    ∃ n tail, n < 256^w ∧ bs = putLE w n ++ tail ∧ bs.length = w + tail.length := by
  have total : ∃ n tail, getLE w bs = some (n, tail) := by
    induction w generalizing bs with
    | zero => exact ⟨0, bs, rfl⟩
    | succ w ih =>
      cases bs with
      | nil => simp at room
      | cons b bs =>
        obtain ⟨n, tail, eq⟩ := ih (bs := bs) (by simpa using room)
        exact ⟨b.toNat + 256*n, tail, by rw [getLE, eq]; rfl⟩
  obtain ⟨n, tail, eq⟩ := total
  obtain ⟨bound, enc⟩ := getLE_iff.mp eq
  exact ⟨n, tail, bound, enc, by rw [enc, List.length_append, putLE_length]⟩

private theorem table (ids : List Nat) {bs : Bytes} (room : 16 * ids.length ≤ bs.length) :
    ∃ (xs : Store) (tail : Bytes), xs.map Prod.fst = ids ∧ (∀ p ∈ xs, fits p.2) ∧
      bs = xs.flatMap (fun p => putAccount p.2) ++ tail := by
  induction ids generalizing bs with
  | nil => exact ⟨[], bs, rfl, by simp, rfl⟩
  | cons i ids ih =>
    rw [List.length_cons] at room
    obtain ⟨e, mid, ef, ep, el⟩ := word 8 (bs := bs) (by omega)
    obtain ⟨f, rest, ff, fuel, fl⟩ := word 8 (bs := mid) (by omega)
    obtain ⟨xs, tail, keys, balances, enc⟩ := ih (bs := rest) (by omega)
    refine ⟨(i, ⟨e, f⟩) :: xs, tail, congrArg (List.cons i) keys,
      List.forall_mem_cons.mpr ⟨⟨ef, ff⟩, balances⟩, ?_⟩
    simp only [ep, fuel, enc, List.flatMap_cons, putAccount, List.append_assoc]

/-- Ten fixed bytes and at most sixteen account rows suffice for every mask. -/
theorem header {raw : Bytes} (enough : 266 ≤ raw.length) :
    (∃ tail, raw = putLE 8 0 ++ tail) ∨
    (∃ n tail, n ≠ 0 ∧ n < 2^64 ∧ raw = putLE 8 n ++ putLE 2 0 ++ tail) ∨
    ∃ h tail, readHeader raw = some (h, tail) := by
  obtain ⟨n, mid, nf, nonce, nl⟩ := word 8 (bs := raw) (by omega)
  by_cases nz : n = 0
  · exact .inl ⟨mid, nz ▸ nonce⟩
  obtain ⟨m, body, mf, mask, ml⟩ := word 2 (bs := mid) (by omega)
  by_cases mz : m = 0
  · exact .inr (.inl ⟨n, body, nz, nf, by rw [nonce, mask, mz, List.append_assoc]⟩)
  have bound : (owners m).length ≤ 16 := by
    unfold owners
    exact Nat.le_trans (List.length_filter_le ..) (by simp)
  obtain ⟨xs, tail, keys, balances, enc⟩ := table (owners m) (bs := body) (by omega)
  refine .inr (.inr ⟨⟨n, m, xs⟩, tail, readHeader_iff.mpr
    ⟨⟨nz, nf, mz, mf, keys, balances⟩, ?_⟩⟩)
  simp only [nonce, mask, enc, Header.bytes, List.append_assoc]

end FormLang.Architecture.ServiceResident.Raw
