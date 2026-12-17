import FormLang.Architecture.ServiceResidentCirculateChain

namespace FormLang.Architecture.ServiceResidentWitnessElf.Circulate
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Packet (Code)
open Sys.KService (Bank)
open Sys.KResident (Header Batch Entry State play Store History play_history)
open Sys.KReady.Progress (Call Round Drain Fragment Invocation drain_play maskFlag)
open ServicePilotRecurring (counter)
open ServicePilotLiveDecode (bytes)
open Sys.KService (Request)
open Sys.KServiceSession (Frame)
open Repeat (Channels)
open Resume (Work Report)

variable {ram : BootByteWalk.Bytes} {origin : XSt} {h : Header} {f : Controller.Inputs}
variable {n j m ptr : Nat} {s t : Bank} {x y : XSt} {e : Entry} {es : List Entry}
variable {first : Bool} {u w : Status} {io : Channels} {c last : Call} {cs : List Call}
variable {rows : List Row} {row : Row} {out : End}

/-- Reference bill offsets for the fixed 64-bit projection, not hardware cycles. -/
theorem locate {k : Nat} (lt : k < invoice rows out) :
    (∃ (i : Nat) (r : Row) (j : Nat), rows[i]? = some r ∧
      k = ((rows.take i).map Row.price).sum + j ∧ j < r.price) ∨
    (∃ j, k = (rows.map Row.price).sum + j ∧ j < out.extra) := by
  induction rows generalizing k with
  | nil => exact .inr ⟨k, by simp, by simpa [invoice] using lt⟩
  | cons a as ih =>
    by_cases h : k < a.price
    · exact .inl ⟨0, a, k, rfl, by simp, h⟩
    have tail : k - a.price < invoice as out := by
      simp only [invoice, List.map_cons, List.sum_cons] at lt ⊢
      omega
    rcases ih tail with ⟨i, r, j, ri, eq, bound⟩ | ⟨j, eq, bound⟩
    · refine .inl ⟨i+1, r, j, ri, ?_, bound⟩
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
      omega
    · refine .inr ⟨j, ?_, bound⟩
      simp only [List.map_cons, List.sum_cons]
      omega

theorem disjoint {i j : Nat} {r t : Row} (ri : rows[i]? = some r)
    (tj : rows[j]? = some t) (lt : i < j) :
    ((rows.take i).map Row.price).sum + r.price ≤ ((rows.take j).map Row.price).sum := by
  induction rows generalizing i j with
  | nil => simp at ri
  | cons a as ih =>
    cases j with
    | zero => omega
    | succ j =>
      cases i with
      | zero =>
        simp at ri
        subst r
        simp
      | succ i =>
        have bound := ih (i := i) (j := j) ri tj (Nat.lt_of_succ_lt_succ lt)
        simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
        omega

#print axioms locate
#print axioms disjoint

end FormLang.Architecture.ServiceResidentWitnessElf.Circulate
