import FormLang.Architecture.ServiceResidentRestartBind
import FormLang.Architecture.ServiceResidentRestartCut
import FormLang.Architecture.ServiceResidentRestartRows
import FormLang.Architecture.ServiceResidentRestartGap
import FormLang.Architecture.ServiceResidentRestartJoin

namespace FormLang.Architecture.ServiceResident.Grant.Restart
open Sys.KResident Sys.KResident.Review
open Sys.KService (Account Request Response)
open Sys.KServiceSession (Frame)
open Sys.KServiceRecovery (Job price)
open Sys.KResident.Rate (Snapshot Record)

/-- No complete header, ACK, timely delivery, or session end is required.
A byte cut is taken from the successful predictor forecast, not its output. -/
def Visit.received (b : Visit) (rx : Bytes) : Prop :=
  ∃ t tail, Stream.predict? b.header (b.turns.map Exchange.data) [0,0] = some t ∧
    t.input = rx ++ tail

/-- Chronological projected charges of this one principal. Each cut may be
empty, even when all the approved exchanges were paid for. -/
inductive Charged : List Part → List Entry → Prop where
  | nil : Charged [] []
  | boot {b : Visit} {rx ps es} (cut : b.received rx) (tail : Charged ps es) :
      Charged (.boot b :: ps) (owned b.slot (Charge.ledger rx) ++ es)
  | gap {ps es} (g : Lost) (tail : Charged ps es) : Charged (.gap g :: ps) es

/-- All and only the approved frames for this slot. A change of slot changes
only the externally supplied principal tag, never the request bytes. -/
def Visit.Booked (b : Visit) (p : Nat) (a z : Snapshot) (log : List Record) : Prop :=
  ∃ h m u n bs t, start? b.header b.initial = some (h,m) ∧ m.lookup b.slot = some a ∧
    Approved h h.start m b.turns u n ∧ z = view n b.slot ∧ Verified h m b.turns u n bs t ∧
    Rate.Trace p a log z ∧ AllPaid log ∧
    (log.filterMap granted).map Job.f =
      (((bs.flatMap Batch.submitted).filter fun f => b.slot == f.owner).map (frame p))

/-- Keep each boot and each interrupted reservation in chronological order.
A silent predecessor is not padded out with a fictitious VM execution. -/
inductive Recorded (p : Nat) : Snapshot → List Part → Snapshot → List Record → Prop where
  | nil (a) : Recorded p a [] a []
  | boot {a b z ps xs ys} {v : Visit} (paid : v.Booked p a b xs) (later : Recorded p b ps z ys) :
      Recorded p a (.boot v :: ps) z (xs ++ ys)
  | gap {a b z ps ys} {g : Lost} (ok : g.run p a = some b) (later : Recorded p b ps z ys) :
      Recorded p a (.gap g :: ps) z (g.action p a :: ys)

private theorem visit {b : Visit} {a z} (ok : b.run a = some z) (p : Nat) :
    ∃ log, b.Booked p a z log ∧ Rate.Trace p a log z ∧
      ∀ rx, b.received rx → Linked p a log z (owned b.slot (Charge.ledger rx)) := by
  obtain ⟨h,m,u,n,start,here,approved,rfl⟩ := Visit.run_iff.mp ok
  obtain ⟨_,eq,_⟩ := recovered start here
  obtain ⟨bs,t,v⟩ := verify start approved
  obtain ⟨log,tr,all,frames,pick⟩ := paid_rows v p b.slot
  rw [eq] at tr
  refine ⟨log,⟨h,m,u,n,bs,t,start,here,approved,rfl,v,tr,all,frames⟩,tr,?_⟩
  rintro rx ⟨w,rest,cast,cut⟩
  rw [(start_iff.mp start).2.1, v.forecast] at cast
  cases cast
  obtain ⟨js,other,hs,result⟩ := pick _ (Grant.prefix v.run ⟨rest,cut⟩)
  exact ⟨tr,js,hs.symm ▸ List.sublist_append_left js other,result⟩

/-- The record sequence and both balance endpoints are fixed *before*
choosing any receive cuts. No cross-VM continuity of slot numbers or of
volatile state. Identity and custody of the evidence remain premises. -/
theorem recorded {p a ps z} (ok : replay p a ps = some z) :
    ∃ xs, Recorded p a ps z xs ∧ Rate.Trace p a xs z ∧ ∀ es, Charged ps es → Linked p a xs z es := by
  induction ps generalizing a with
  | nil =>
    change some a = some z at ok
    cases ok
    exact ⟨[],.nil _,.nil _,fun es h => by cases h; exact Linked.empty p _⟩
  | cons part ps ih =>
    obtain ⟨b,head,rest⟩ := (split (xs := [part]) (ys := ps)).mp ok
    simp [replay,List.foldlM_cons] at head
    obtain ⟨ys,later,tr,more⟩ := ih rest
    cases part with
    | boot v =>
      obtain ⟨xs,book,first,pick⟩ := visit head p
      refine ⟨xs ++ ys,.boot book later,concat first tr,?_⟩
      intro es c
      cases c with
      | boot cut tail => exact (pick _ cut).append (more _ tail)
    | gap g =>
      have step := Lost.step (p := p) (g := g) (a := a) head
      refine ⟨_ :: ys,.gap head later,.cons step tr,?_⟩
      intro es c
      cases c with
      | gap _ tail => exact (Linked.gap step).append (more _ tail)

theorem issued {p a ps z} (ok : replay p a ps = some z) :
    ∃ xs, Rate.Trace p a xs z ∧ ∀ es, Charged ps es → Linked p a xs z es := by
  obtain ⟨xs,_,tr,link⟩ := recorded ok
  exact ⟨xs,tr,link⟩

#print axioms recorded
#print axioms visit
#print axioms issued

end FormLang.Architecture.ServiceResident.Grant.Restart
