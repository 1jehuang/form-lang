import FormLang.Architecture.ServiceResidentConformReceipt

namespace FormLang.Architecture.ServiceResidentWitnessElf.Conform
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident (Header Entry bank History owned)
open Circulate (Row)
open Sys.KServiceRecovery (Job price)

variable {ram : BootByteWalk.Bytes} {x : XSt} {st d : Status} {h : Header}
variable {f : Controller.Inputs} {actual : List Entry}

theorem debit {e : Entry} {row : Row} {i : Nat} {job : Job}
    (o : Bootstrap.Occurrence ram x h f st d 0 (bank h.accounts) actual i e row)
    (post : e.post = job.after) (bill : e.charge = price job.q)
    (one : Sys.KServiceLedger.tickets e.response = 1) :
    Admission.account Admission.bankLayout row.input e.frame.owner = job.a ∧
    Admission.account Admission.bankLayout row.sel e.frame.owner = job.a ∧
    Admission.account Admission.bankLayout row.report.charged e.frame.owner = job.after ∧
    Admission.account Admission.bankLayout row.report.pub e.frame.owner = job.after := by
  obtain ⟨_,a⟩ := o.attempt
  obtain ⟨_,_,delivery⟩ := a.job.settled.projected
  have recEq := o.record
  subst e
  have hi : row.entry.frame.owner < 16 := a.job.source.owner ▸ a.job.source.small
  have hist : History (0+i) row.report.before [row.entry] (0+i+1) row.report.after := by
    have eq : row.entry = ⟨row.entry.frame, 0+i+1, row.entry.response,
        row.report.after row.entry.frame.owner⟩ := by rw [← a.number, ← delivery.balance]
    rw [eq]
    exact .cons delivery.post.ledger (.nil _ _)
  have after := delivery.balance.symm.trans post
  have acc := hist.accounting row.entry.frame.owner
  simp only [owned, List.filter_cons, beq_self_eq_true, ↓reduceIte, List.filter_nil,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
    after, bill, one, job.debited.1, job.debited.2.1, job.ready.1] at acc
  have before : row.report.before row.entry.frame.owner = job.a := by
    have fields : ∀ b c : Sys.KService.Account, b.epoch = c.epoch → b.fuel = c.fuel → b = c := by
      rintro ⟨_,_⟩ ⟨_,_⟩ rfl rfl
      rfl
    exact fields _ _ (Nat.add_right_cancel acc.2.symm) acc.1.symm
  exact ⟨(a.before.live.held _ hi).trans before, (delivery.before.held _ hi).trans before,
    (a.job.settled.entered.1 _ hi).trans after, (a.job.source.accounts _ hi).trans after⟩

#print axioms debit

end FormLang.Architecture.ServiceResidentWitnessElf.Conform
