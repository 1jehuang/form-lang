import FormLang.Architecture.ServiceResidentRosterCover

namespace FormLang.Architecture.ServiceResident.Grant.Restart.Roster
open Sys.KResident Sys.KResident.Review
open Sys.KResident.Rate (Snapshot)

open ServiceResidentWitnessElf

/-- A publication belongs to a particular checked principal. The public
ledger is read at this row's RX cursor, not at the end of the session.
The same visit and live capture can be used with Custody.Live.service. -/
structure Attribution (b : Boot) (a z : Directory) (v : Custody.Capture)
    (i : Nat) (row : Circulate.Row) (p : Nat) (x y : Snapshot) : Prop where
  label : b.seats.lookup row.entry.frame.owner = some p
  initial : a p = some x
  final : z p = some y
  visit : (b.visit row.entry.frame.owner).run x = some y
  live : Custody.Live (b.visit row.entry.frame.owner) v
  hit : (Fence.published v.rows v.legs)[i]? = some row
  issued : Charge.ledger (Raw.window v.data 0 row.io.rx) = v.log.take (i+1)
  exclusive : ∀ q, row.entry ∈ select q (.boot b) (v.log.take (i+1)) ↔ q = p
  balance :
    let now := Admission.account Admission.bankLayout row.report.pub row.entry.frame.owner
    let seen := select p (.boot b) (v.log.take (i+1))
    now.fuel + (seen.map Entry.charge).sum = x.account.fuel ∧
    now.epoch = x.account.epoch + seen.length ∧
    now.epoch ≤ y.account.epoch ∧ y.account.fuel ≤ now.fuel

theorem publication {b : Boot} {a z v i row}
    (ok : b.apply? a = some z) (r : Custody.Live (b.visit 0) v)
    (hit : (Fence.published v.rows v.legs)[i]? = some row) :
    ∃ p x y, Attribution b a z v i row p x y := by
  obtain ⟨_,_,_,_,c⟩ := apply_iff.mp ok
  have mem : row.entry ∈ v.log.take (i+1) := by
    obtain ⟨bound,eq⟩ := List.getElem?_eq_some_iff.mp hit
    rw [Custody.Capture.log,← Custody.published,← List.map_take,
      List.take_succ_eq_append_getElem bound,eq]
    simp
  obtain ⟨p,label,only⟩ := c.payer (.live r (i+1)) mem
  have seat := c.owner_iff.mp label
  obtain ⟨x,y,hx,hy,visit⟩ := c.visit seat
  have live := relabel r row.entry.frame.owner
  have issued := (live.at_row visit hit).2.2
  refine ⟨p,x,y,label,hx,hy,visit,live,hit,issued,only,?_⟩
  simpa only [select,c.index_iff.mpr seat,Boot.visit,issued] using live.account visit hit

#print axioms Attribution
#print axioms publication

end FormLang.Architecture.ServiceResident.Grant.Restart.Roster
