import FormLang.Architecture.ServiceResidentOuterSegment

namespace FormLang.Architecture.ServiceResidentWitnessElf.Outer
open Backend.X64 (XSt)
open ServiceResidentDma (reserved)
open ServicePilotLiveDecode (bytes)
open BootByteWalk (Bytes)

open ServiceResident (billed delivery_price)
open ServiceResidentWipe.Scrub (Text)
open Sys.KResident (Entry)
variable {ram : Bytes} {f : Controller.Inputs} {nonce : Nat} {x y z : XSt}
  {es more : List Entry} {e : Entry}

private theorem one {u v m c n s t fs k} (pick : Scheduler.Pick x u m c)
    (d : Controller.Delivery ram f nonce n s t fs u e v k) (txt : Text (bytes x))
    (next : Text (bytes (Controller.complete v e.frame.owner)) →
      Segment ram f nonce (Controller.complete v e.frame.owner) es y) :
    Segment ram f nonce x (e :: es) y := by
  have first := publication pick d txt
  have last := next (first.text.move (ServiceResidentWipe.Scrub.scheduled (Scheduler.advance_frame _)))
  exact Segment.join ⟨first.frame.trans (advance _),
    first.text.move (ServiceResidentWipe.Scrub.scheduled (Scheduler.advance_frame _)),first.atCall⟩ last

theorem through {rest cs k} (p : Controller.Through ram f nonce rest x cs es y k)
    (txt : Text (bytes x)) : Segment ram f nonce x es y := by
  induction p with
  | nil => exact ⟨.refl _,txt,by simp⟩
  | cons _ pick _ d _ ih => exact one pick d txt ih

theorem sweep {last cs ops a b} (p : Controller.Sweep ram f nonce last x cs es y ops a b)
    (txt : Text (bytes x)) : Segment ram f nonce x es y := by
  induction p with
  | stop _ miss =>
    exact ⟨scheduled miss.call.frame,txt.move (ServiceResidentWipe.Scrub.scheduled miss.call.frame),by simp⟩
  | step _ pick _ d _ ih => exact one pick d txt ih

theorem intake {h s b} (valid : Sys.KResident.Batch.Valid h s b) (hi : s.cursor < 16)
    (empty : Intake.Pending x []) (txt : Text (bytes x)) :
    Segment ram f h.nonce x [] (Controller.intake x b) :=
  ⟨received valid hi empty,txt.move (ServiceResidentWipe.Scrub.received valid hi empty),by simp⟩

theorem turn {h s b r k} (p : Controller.TurnRun ram f h s x b r y k)
    (txt : Text (bytes x)) : Segment ram f h.nonce x (Sys.KResident.play s b).entries y := by
  have read := intake (ram := ram) (f := f) p.valid p.cursor p.before.pending txt
  exact read.join (sweep p.path.steps read.text)

theorem loop {h s bs rs ops a k} (p : Controller.Loop ram f h s x bs rs es y ops a k)
    (txt : Text (bytes x)) : Segment ram f h.nonce x es y := by
  induction p with
  | stop => exact ⟨.refl _,txt,by simp⟩
  | turn run _ ih =>
    have first := turn run txt
    exact first.join (ih first.text)

#print axioms through
#print axioms sweep
#print axioms intake
#print axioms turn
#print axioms loop

end FormLang.Architecture.ServiceResidentWitnessElf.Outer
