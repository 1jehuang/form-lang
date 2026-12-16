import FormLang.Architecture.ServiceResidentOuterFrame
import FormLang.Architecture.ServiceResidentOuterServe
import FormLang.Architecture.ServiceResidentScrubChain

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

/-- The selected machine is retained, including its cleanup code and the
exterior RAM it inherited before the debit. No endpoint is chosen anew. -/
def Selected (ram : Bytes) (f : Controller.Inputs) (nonce : Nat) (x : XSt) (e : Entry) : Prop :=
  ∃ u n s t fs v, Controller.Delivery ram f nonce n s t fs u e v (billed e) ∧
    Keeps x u ∧ Text (bytes u)

structure Segment (ram : Bytes) (f : Controller.Inputs) (nonce : Nat) (x : XSt)
    (es : List Entry) (y : XSt) : Prop where
  frame : Keeps x y
  text : Text (bytes y)
  atCall : ∀ e ∈ es, Selected ram f nonce x e

theorem Segment.join (p : Segment ram f nonce x es y) (q : Segment ram f nonce y more z) :
    Segment ram f nonce x (es ++ more) z := by
  refine ⟨p.frame.trans q.frame, q.text, ?_⟩
  intro e he
  rcases List.mem_append.mp he with a | a
  · exact p.atCall _ a
  obtain ⟨u,n,s,t,fs,v,step,before,txt⟩ := q.atCall _ a
  exact ⟨u,n,s,t,fs,v,step,p.frame.trans before,txt⟩

theorem publication {u v m c n s t fs k} (pick : Scheduler.Pick x u m c)
    (d : Controller.Delivery ram f nonce n s t fs u e v k) (txt : Text (bytes x)) :
    Segment ram f nonce x [e] (Controller.publish v e.frame.owner) := by
  obtain ⟨body,clear,write⟩ := delivered d
  have start := txt.move (ServiceResidentWipe.Scrub.scheduled pick.frame)
  have hi := (d.before.pending.rows _ (.head _)).owner
  have price : k = billed e := (delivery_price d).1
  refine ⟨(scheduled pick.frame).trans (body.trans (clear.trans write)),start.move ?_,?_⟩
  · intro a ha
    unfold ServiceResidentWipe.Scrub.Site at ha
    exact (d.output.frame _ (by omega)).trans ((d.clearSlot.keep.frame _ (by omega)).trans
      (ServiceResidentWipe.Scrub.admitted d.path hi a ha))
  · intro b hb
    obtain rfl := List.mem_singleton.mp hb
    exact ⟨u,n,s,t,fs,v,price ▸ d,scheduled pick.frame,start⟩

#print axioms Segment.join
#print axioms publication

end FormLang.Architecture.ServiceResidentWitnessElf.Outer
