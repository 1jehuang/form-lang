import FormLang.Architecture.ServiceResidentSweepCut

namespace FormLang.Architecture.ServiceResident.Abort
open ServiceResidentWitnessElf Sys.KResident Sys.KServiceSession

private theorem other {s f r t i} (step : Step s f r t) (ne : i ≠ f.owner) :
    t i = s i := by
  cases step with
  | malformed => rfl
  | decoded ok _ => simp [Sys.KTrace.update, (Frame.bounds ok).1, ne]

private theorem moveBank {s x y} (h : Admission.Holds s x) (keep : Scheduler.Frame x y) :
    Admission.Holds s y := by
  apply h.transport
  intro a lo hi
  exact keep.keep a (by unfold Scheduler.GP; omega) (by unfold Scheduler.Private; omega)

private theorem one {ram f nonce m x u c a s t fs e v k initial next}
    (pick : Scheduler.Pick x u m c)
    (d : Controller.Delivery ram f nonce a s t fs u e v k)
    (held : Admission.Holds initial x) (step : Step initial e.frame e.response next)
    (balance : e.post = next e.frame.owner) :
    Admission.Holds next (Controller.publish v e.frame.owner) := by
  intro i hi
  refine (d.output.bank i hi).trans ?_
  by_cases eq : i = e.frame.owner
  · subst i; exact d.balance.symm.trans balance
  rw [other d.post.ledger eq, other step eq]
  exact (d.before.held i hi).symm.trans (moveBank held pick.frame i hi)

/-- The matching history determines every resident row at the publication cut. -/
theorem bankAt {ram f nonce n m x cs pre w j u c a s t e post v k initial final}
    (prior : Controller.Through ram f nonce (e::post) x cs pre w j)
    (pick : Scheduler.Pick w u m c)
    (d : Controller.Delivery ram f nonce a s t (post.map Sys.KResident.Entry.frame) u e v k)
    (held : Admission.Holds initial x)
    (hist : Sys.KResident.History n initial (pre ++ [e]) e.number final) :
    Admission.Holds final (Controller.publish v e.frame.owner) := by
  induction prior generalizing initial n with
  | nil =>
    cases hist with
    | cons step tail =>
      cases tail
      exact one pick d held step rfl
  | cons _ p _ delivery _ ih =>
    cases hist with
    | cons step tail =>
      exact ih pick (moveBank (one p delivery held step rfl) (Scheduler.advance_frame _)) tail

#print axioms bankAt
end FormLang.Architecture.ServiceResident.Abort
