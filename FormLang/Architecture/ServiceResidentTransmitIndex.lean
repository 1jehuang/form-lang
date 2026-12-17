import FormLang.Architecture.ServiceResidentTransmitRows

namespace FormLang.Architecture.ServiceResidentWitnessElf.Transmit
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)

theorem Rows.atIndex {ram f nonce st j ops es xs slots} {n : Nat} {e}
    (r : Rows ram f nonce st j ops es xs slots) (row : es[n]? = some e) :
    ∃ x a v bank fs t, xs[n]? = some x ∧ slots[n]? = some a ∧
      Sent ram f nonce st j ops x e a v bank fs t := by
  induction r generalizing n with
  | nil => simp at row
  | cons sent _ ih =>
    cases n with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at row
      subst e
      exact ⟨_, _, _, _, _, _, rfl, rfl, sent⟩
    | succ n => exact ih (n := n) row

private theorem walkLe {st i j ops} (w : Traffic.Walk st i ops j true ops) : i ≤ j := by
  obtain ⟨_, _, _, eq, _⟩ := ServiceResident.Abort.cost w
  omega

private theorem lower {nonce st j ops i es slots} {n : Nat} {b}
    (w : Timed nonce st j ops i es slots) (right : slots[n]? = some b) : i ≤ b.first := by
  induction w generalizing n with
  | nil => simp at right
  | cons start valid _ ih =>
    cases n with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at right
      subst b
      exact start
    | succ n =>
      exact Nat.le_trans start (Nat.le_trans (walkLe valid.tx)
        (Nat.le_trans (walkLe valid.ack) (ih (n := n) right)))

theorem Timed.ordered {nonce st j ops i es slots} {m n : Nat} {a b}
    (w : Timed nonce st j ops i es slots) (lt : m < n)
    (left : slots[m]? = some a) (right : slots[n]? = some b) : a.afterACK ≤ b.first := by
  induction w generalizing m n with
  | nil => simp at left
  | cons _ _ tail ih =>
    cases n with
    | zero => exact False.elim (Nat.not_lt_zero _ lt)
    | succ n =>
      cases m with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at left
        subst a
        exact lower (n := n) tail right
      | succ m => exact ih (Nat.lt_of_succ_lt_succ lt) left right

#print axioms Rows.atIndex
#print axioms Timed.ordered

end FormLang.Architecture.ServiceResidentWitnessElf.Transmit
