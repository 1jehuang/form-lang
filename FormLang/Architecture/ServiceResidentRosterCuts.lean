import FormLang.Architecture.ServiceResidentRosterDefs
import FormLang.Architecture.ServiceResidentCustody

namespace FormLang.Architecture.ServiceResident.Grant.Restart.Roster
open Sys.KResident Sys.KResident.Review
open Sys.KResident.Rate (Snapshot)
open ServiceResidentWitnessElf

/-- A single publication prefix per boot, *not* an independent execution
per principal. The slot field only labels a Visit, not its consumed bytes. -/
inductive Cut : Event → List Entry → Prop where
  | gap (p : Nat) (g : Lost) : Cut (.gap p g) []
  | stop (b : Boot) (empty : b.turns = []) : Cut (.boot b) []
  | live {b : Boot} {c} (r : Custody.Live (b.visit 0) c) (k : Nat) :
      Cut (.boot b) (c.log.take k)

/-- One common predicted tape and immediate realization for a whole boot. -/
inductive Full : Event → List Entry → Prop where
  | gap (p : Nat) (g : Lost) : Full (.gap p g) []
  | boot {b : Boot} {tape : Stream.Trace}
      (forecast : Stream.predict? b.header (b.turns.map Exchange.data) [0,0] = some tape)
      (run : Custody.Stopped (b.visit 0) tape ∨ Custody.Complete (b.visit 0) tape) :
      Full (.boot b) tape.entries

/-- Pair every event with exactly one list. In particular zipWith below
cannot silently discard a boot or a cut. -/
inductive Shared (r : Event → List Entry → Prop) : List Event → List (List Entry) → Prop where
  | nil : Shared r [] []
  | cons {e es log rows} (one : r e es) (rest : Shared r log rows) :
      Shared r (e :: log) (es :: rows)

/-- Follow the principal, not the numeric guest slot. -/
def select (p : Nat) : Event → List Entry → List Entry
  | .gap _ _, _ => []
  | .boot b, es => match b.index p with
    | some i => owned i es
    | none => []

def history (p : Nat) (events : List Event) (rows : List (List Entry)) :=
  (events.zipWith (select p) rows).flatten

/-- Observation does not consult the label of a visit. Approving its
debit and choosing its payee, in contrast, require the checked roster. -/
theorem relabel {b : Boot} {c} (r : Custody.Live (b.visit 0) c) (i : Nat) :
    Custody.Live (b.visit i) c :=
  ⟨r.startup, r.active, r.path, r.matchInput⟩

#print axioms relabel
end FormLang.Architecture.ServiceResident.Grant.Restart.Roster
