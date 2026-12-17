import FormLang.Architecture.ServiceResidentCustodyCut

namespace FormLang.Architecture.ServiceResidentWitnessElf.Custody
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident
open Sys.KResident.Review (Book Exchange Approved start? start_iff view)
open Sys.KResident.Rate (Snapshot Record)
open Sys.KServiceRecovery (Job)
open ServiceResident
open ServiceResident.Grant (Verified offered)
open ServiceResident.Grant.Restart (Part Visit Lost Linked Audit replay Charged)
open ServiceResidentBus (Pulse ticks)
open Circulate (Row End)
open Roundtrip (Leg Result)

private theorem tickets {a es js} (h : Grant.Matched a es js) :
    (es.map fun e => Sys.KServiceLedger.tickets e.response).sum = es.length := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ one _ ih => simp [one, ih, Nat.add_comm]

theorem Live.account {b c a z} {i : Nat} {row : Row} (r : Live b c) (ok : b.run a = some z)
    (hit : (Fence.published c.rows c.legs)[i]? = some row) :
    let now := Admission.account Admission.bankLayout row.report.pub b.slot
    let seen := owned b.slot (Charge.ledger (Raw.window c.data 0 row.io.rx))
    now.fuel + (seen.map Entry.charge).sum = a.account.fuel ∧
    now.epoch = a.account.epoch + seen.length ∧
    now.epoch ≤ z.account.epoch ∧ z.account.fuel ≤ now.fuel := by
  obtain ⟨m,w,n,bs,tape,start,lookup,_,finish,receipt⟩ := r.review ok
  obtain ⟨lt,initial,bankEq⟩ := Grant.Restart.recovered start lookup
  obtain ⟨_,_,_,_,cuts,_⟩ := Conform.lanes receipt.verified receipt.issued b.slot
  have post := cuts (i+1)
  rw [initial, ← finish] at post
  obtain ⟨_,_,_,matched⟩ := post.jobs
  have occ := Expiration.occurrence r.path hit
  obtain ⟨_,p⟩ := occ.attempt
  obtain ⟨_,hist,agree⟩ := occ.ledger
  have single : History (0+i) row.report.before [row.entry] (0+i+1) row.report.after := by
    have eq : row.entry = ⟨row.entry.frame, 0+i+1, row.entry.response,
        row.report.after row.entry.frame.owner⟩ := by rw [← p.number, ← p.ledger.2]
    rw [eq]
    exact .cons p.ledger.1 (.nil _ _)
  obtain ⟨f,e⟩ := hist.accounting b.slot
  rw [bankEq, ← agree _ lt] at f e
  obtain ⟨g,d⟩ := single.accounting b.slot
  have split : c.log.take (i+1) = c.log.take i ++ [row.entry] := by
    obtain ⟨bound,eq⟩ := List.getElem?_eq_some_iff.mp hit
    rw [Capture.log, ← published, ← List.map_take, ← List.map_take,
      List.take_succ_eq_append_getElem bound, eq, List.map_append, List.map_singleton]
  have count := tickets matched
  dsimp only
  rw [(r.at_row ok hit).2.2, p.job.source.accounts _ lt]
  have billed := post.billed
  have charged := post.charged
  rw [split] at count billed charged ⊢
  simp only [Capture.log, owned, List.filter_append, List.map_append, List.sum_append,
    List.length_append] at count billed charged f e g d ⊢
  omega

#print axioms Live.account
end FormLang.Architecture.ServiceResidentWitnessElf.Custody
