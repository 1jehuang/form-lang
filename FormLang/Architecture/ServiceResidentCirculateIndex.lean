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

theorem Chain.prefix (p : Chain ram origin h f u w n s es first x io rows out) :
    rows.map Row.entry = es.take rows.length ∧ rows.length ≤ es.length := by
  induction p with
  | done | full | refused => simp
  | more _ _ ih => simp [ih.1, ih.2]

theorem Chain.atIndex (p : Chain ram origin h f u w n s es first x io rows out)
    {i : Nat} (atRow : rows[i]? = some row) :
    es[i]? = some row.entry ∧ ∃ t, Attempt ram origin h f u w (n+i) t (es.drop (i+1)) row := by
  induction p generalizing i with
  | done | full => simp at atRow
  | refused a _ =>
    cases i with
    | zero =>
      simp at atRow
      subst row
      exact ⟨rfl, _, a⟩
    | succ => simp at atRow
  | more a _ ih =>
    cases i with
    | zero =>
      simp at atRow
      subst row
      exact ⟨rfl, _, a⟩
    | succ i =>
      simp only [List.getElem?_cons_succ] at atRow
      simpa only [List.getElem?_cons_succ, List.drop_succ_cons, Nat.add_assoc,
        Nat.add_comm 1, Nat.succ_eq_add_one] using ih atRow

#print axioms Chain.prefix
#print axioms Chain.atIndex

end FormLang.Architecture.ServiceResidentWitnessElf.Circulate
