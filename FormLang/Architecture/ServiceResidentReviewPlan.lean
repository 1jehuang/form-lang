import FormLang.Sys.KResidentReviewTurns
import FormLang.Sys.KResidentReviewRowsBound
import FormLang.Sys.KResidentReviewSplice
import FormLang.Sys.KResidentReviewFramed
import FormLang.Architecture.ServiceResidentReviewAligned
import FormLang.Architecture.ServiceResidentReviewEntry
import FormLang.Architecture.ServiceResidentReviewClock

/-! Extract a paid trace from the private predictor's actual checks. The
canonical stop completes a forecast, not a claim of guest delivery. -/
namespace FormLang.Architecture.ServiceResident.Grant
open Sys.KResident Sys.KResident.Review
open Sys.KServiceRecovery (Job)

structure Verified (h : Header) (m : Book) (xs : List Exchange) (u : State) (n : Book)
    (bs : List Batch) (t : Stream.Trace) : Prop where
  run : Session t.input t.output h bs t.entries u
  forecast : Stream.predict? h.bytes (xs.map Exchange.data) [0,0] = some t
  after : t.after = u
  order : xs.map Exchange.data = bs.map Batch.bytes
  copied : xs.map Exchange.retained = xs.map Exchange.data
  space : Small n
  balance : ∀ i, (view n i).account = bank u.accounts i
  paid : ∀ i, ∃ log, Lane h bs i (view m i) log (view n i) ∧ AllPaid log ∧
    (log.filterMap granted).map Job.f = ((bs.flatMap Batch.submitted).filter fun f => i == f.owner)

theorem verify {hdr initial h m xs u n} (start : start? hdr initial = some (h,m))
    (ok : Approved h h.start m xs u n) :
    ∃ bs t, Verified h m xs u n bs t := by
  obtain ⟨valid,_,seed,initialEq⟩ := start_iff.mp start
  obtain ⟨bs,posts,input,output,es,body,d,fold⟩ := ok.schedule
  have s := Session.run valid d
  let t : Stream.Trace := ⟨h.bytes ++ input, h.ready ++ output, es, u⟩
  refine ⟨bs,t,s,?_,rfl,body,ok.equal,ok.small (decoded_small seed),aligned s initialEq fold,?_⟩
  · rw [body]
    exact Stream.predict?_iff.mpr ⟨h,bs,rfl,rfl,rfl,s⟩
  intro i
  obtain ⟨log,tr,all,frames⟩ := projected fold i
  have pre : (view m i).account = bank h.accounts i := by rw [← initialEq, bank_view]
  exact ⟨log,paid_lane pre tr all frames,all,frames⟩

/-- At any approved cut the next true verdict pays for the exact entry,
without assuming the caller supplied a consistent pre-turn account. -/
theorem before_turn {hdr initial h m xs u n a t p e}
    (start : start? hdr initial = some (h,m)) (ok : Approved h h.start m xs u n)
    (turn : Stream.step? h u (Exchange.data a) = some (.turn t))
    (settled : confirm? h u n a.data a.retained a.rows = some (p,true)) (mem : e ∈ t.entries) :
    ∃ (j : Job) (r : Rate.Row), j.f = e.frame ∧ e.post = j.after ∧
      e.charge = Sys.KServiceRecovery.price j.q ∧ Sys.KServiceLedger.tickets e.response = 1 ∧
      (e.response = .cancelled ↔ j.q.cancel = true) ∧
      view p e.frame.owner = ⟨e.post, some r⟩ ∧
      Rate.Step e.frame.owner (view n e.frame.owner) (.paid j r.updated true)
        (view p e.frame.owner) := by
  obtain ⟨_,_,v⟩ := verify start ok
  exact checked_entry turn settled v.balance mem

#print axioms verify
#print axioms before_turn
end FormLang.Architecture.ServiceResident.Grant
