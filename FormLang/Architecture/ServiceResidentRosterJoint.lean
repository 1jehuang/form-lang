import FormLang.Architecture.ServiceResidentRosterObserved
import FormLang.Architecture.ServiceResidentRosterRealize
import FormLang.Architecture.ServiceResidentRosterSupply
import FormLang.Architecture.ServiceResidentRosterCommon
import FormLang.Architecture.ServiceResidentRosterPublication

namespace FormLang.Architecture.ServiceResident.Grant.Restart.Roster
open Sys.KResident Sys.KResident.Review
open Sys.KResident.Rate (Snapshot)

open ServiceResidentWitnessElf

/-- The forecast table is fixed across the directory. No receipt,
principal selection or choice of crash points is needed to build it. -/
structure Joint (a z : Directory) (log : List Event) (rows : List (List Entry)) : Prop where
  checked : run a log = some z
  full : Shared Full log rows
  absent : ∀ p, a p = none → z p = none ∧ parts p log = []
  paid : ∀ p x, a p = some x → ∃ y xs, z p = some y ∧
    Custody.Certificate p x (parts p log) y xs (history p log rows)

theorem execute {a z log} (ok : run a log = some z) : ∃ rows, Joint a z log rows := by
  obtain ⟨rows,full⟩ := realize ok
  refine ⟨rows,ok,full,fun p => (projection ok p).1,?_⟩
  intro p x hx
  obtain ⟨y,hy,path⟩ := (projection ok p).2 x hx
  obtain ⟨xs,all,cert⟩ := Custody.execute path
  rw [cert.full.unique (supplied full p)] at cert
  exact ⟨y,xs,hy,cert⟩

/-- One fixed audit for the payer accounts for every admissible set of
common cuts, including missing jobs and abandoned reservations. -/
theorem Joint.observe {a z log rows} (c : Joint a z log rows) {p x} (hx : a p = some x) :
    ∃ y xs, z p = some y ∧ Custody.Certificate p x (parts p log) y xs (history p log rows) ∧
      ∀ cuts, Shared Cut log cuts → Custody.Observed (parts p log) (history p log cuts) := by
  obtain ⟨y,xs,hy,cert⟩ := c.paid p x hx
  exact ⟨y,xs,hy,cert,fun _ cut => observed cut p⟩

def participants : Event → List Nat
  | .boot b => b.seats.map Prod.snd
  | .gap p _ => [p]

/-- Include every principal at most once, even after a move to another
slot. A reservation can also occur with no boot for its payer. -/
def principals (log : List Event) := (log.flatMap participants).eraseDups

def balance (d : Directory) (ps : List Nat) :=
  ((ps.filterMap d).map fun s => s.account.fuel).sum

def epochs (d : Directory) (ps : List Nat) :=
  ((ps.filterMap d).map fun s => s.account.epoch).sum

def abandoned (a : Directory) (log : List Event) (ps : List Nat) :=
  ps.flatMap fun p => (a p).toList.flatMap fun x => Custody.abandoned p x (parts p log)

def missed (rows cuts : List (List Entry)) :=
  rows.zipWith (fun all sent => all.drop sent.length) cuts

#print axioms Joint
#print axioms execute
#print axioms Joint.observe

end FormLang.Architecture.ServiceResident.Grant.Restart.Roster
