import FormLang.Architecture.ServiceResidentRawFork

/-! A common projected receive stream rules out moving past an RX fork. -/
namespace FormLang.Architecture.ServiceResident.Raw
open Sys.KResident ServiceResidentWitnessElf

private theorem rx_cons {d pos xs} {u : Traffic.Op} (rx : u.transmit = false)
    (h : Follows d pos (u :: xs)) : u.byte = d pos ∧ Follows d (pos+1) xs := by
  simpa [Follows, Traffic.stream, rx, window, List.range_succ_eq_map,
    Function.comp_def, Nat.add_assoc, Nat.add_comm 1] using h

private theorem advance {d pos xs} {u : Traffic.Op} (h : Follows d pos (u :: xs)) :
    Follows d (if u.transmit then pos else pos+1) xs := by
  cases e : u.transmit with
  | false => exact (rx_cons e h).2
  | true => simpa [Follows, Traffic.stream, e] using h

theorem Fork.walk {a b status i j k p q xs ys d pos} (f : Fork a b)
    (r : Traffic.Walk status i a j p xs) (t : Traffic.Walk status i b k q ys)
    (x : Follows d pos xs) (y : Follows d pos ys) :
    j = k ∧ xs = ys ∧ p = false ∧ q = false := by
  obtain ⟨pre,u,v,l,m,rfl,rfl,w,ru,rv,ne⟩ := f
  induction pre generalizing i j k p q xs ys pos with
  | nil =>
    have same {n pass} (h : Traffic.Poll status i v n pass) : Traffic.Poll status i u n pass := by
      simpa only [Traffic.Poll, w, ru, rv] using h
    cases r with
    | stop a =>
      cases t with
      | stop b => exact ⟨(a.unique (same b)).1,rfl,rfl,rfl⟩
      | move b _ => cases (a.unique (same b)).2
    | move a _ =>
      cases t with
      | stop b => cases (a.unique (same b)).2
      | move _ _ => exact (ne ((rx_cons ru x).1.trans (rx_cons rv y).1.symm)).elim
  | cons op pre ih =>
    cases r with
    | stop a =>
      cases t with
      | stop b => exact ⟨(a.unique b).1,rfl,rfl,rfl⟩
      | move b _ => cases (a.unique b).2
    | move a s =>
      cases t with
      | stop b => cases (a.unique b).2
      | move b z =>
        obtain ⟨rfl,_⟩ := a.unique b
        obtain ⟨rfl,rfl,rfl,rfl⟩ := ih (advance x) (advance y) s z
        exact ⟨rfl,rfl,rfl,rfl⟩

#print axioms Fork.walk
end FormLang.Architecture.ServiceResident.Raw
