import FormLang.Architecture.ServiceResidentScrubInvoke
import FormLang.Architecture.ServiceResidentScrubBoot
import FormLang.Architecture.ServiceResidentScrubInstall
import FormLang.Architecture.ServiceResidentScrubLinked
import FormLang.Architecture.ServiceResidentChargeState

/-! Carry the linked cleanup windows through the controller, retaining the
actual selected CPU of each delivery even before the first reply byte. -/
namespace FormLang.Architecture.ServiceResident.Cleanup
open Backend.X64 Sys.KResident ServiceResidentWitnessElf
open ServicePilotLiveDecode (bytes)
open ServiceResidentWipe.Scrub (Text Mapped Site)

open ServiceResidentWipe.Scrub (startup_low words installed received scheduled admitted)

variable {mem : BootByteWalk.Bytes} {f : Controller.Inputs} {nonce : Nat}
  {x y : XSt} {es : List Entry} {e : Entry}

def Issued (mem : BootByteWalk.Bytes) (f : Controller.Inputs) (nonce : Nat) (e : Entry) : Prop :=
  ∃ u n s t fs z, Controller.Delivery mem f nonce n s t fs u e z (billed e) ∧ Text (bytes u)

structure Chain (mem : BootByteWalk.Bytes) (f : Controller.Inputs) (nonce : Nat)
    (es : List Entry) (y : XSt) : Prop where
  text : Text (bytes y)
  issued : ∀ e ∈ es, Issued mem f nonce e

theorem initial {initial plan} (boot : Startup.Run mem initial plan x) : Text (bytes x) := by
  apply words (ram := mem)
  intro a ha
  rcases ha with lo | hi
  · exact startup_low boot a lo
  · exact boot.armed.high a (by omega)

private theorem delivered {u v m c n s t fs k} (pick : Scheduler.Pick x u m c)
    (d : Controller.Delivery mem f nonce n s t fs u e v k) (txt : Text (bytes x)) :
    Text (bytes (Controller.publish v e.frame.owner)) ∧ Issued mem f nonce e := by
  have start := txt.move (scheduled pick.frame)
  have hi := (d.before.pending.rows _ (.head _)).owner
  have price : k = billed e := (delivery_price d).1
  refine ⟨start.move ?_,u,n,s,t,fs,v,price ▸ d,start⟩
  intro a ha
  unfold Site at ha
  exact (d.output.frame _ (by omega)).trans ((d.clearSlot.keep.frame _ (by omega)).trans
    (admitted d.path hi a ha))

private theorem next {u v m c n s t fs k} (pick : Scheduler.Pick x u m c)
    (d : Controller.Delivery mem f nonce n s t fs u e v k) (txt : Text (bytes x))
    (more : Text (bytes (Controller.complete v e.frame.owner)) → Chain mem f nonce es y) :
    Chain mem f nonce (e::es) y := by
  obtain ⟨post,one⟩ := delivered pick d txt
  have tail := more (post.move (scheduled (Scheduler.advance_frame _)))
  exact ⟨tail.text,List.forall_mem_cons.mpr ⟨one,tail.issued⟩⟩

theorem through {rest cs k} (p : Controller.Through mem f nonce rest x cs es y k)
    (txt : Text (bytes x)) : Chain mem f nonce es y := by
  induction p with
  | nil => exact ⟨txt,by simp⟩
  | cons _ pick _ d _ ih => exact next pick d txt ih

theorem sweep {last cs ops a b} (p : Controller.Sweep mem f nonce last x cs es y ops a b)
    (txt : Text (bytes x)) : Chain mem f nonce es y := by
  induction p with
  | stop _ miss => exact ⟨txt.move (scheduled miss.call.frame),by simp⟩
  | step _ pick _ d _ ih => exact next pick d txt ih

private theorem Chain.append {later : List Entry} (p : Chain mem f nonce es x)
    (q : Chain mem f nonce later y) : Chain mem f nonce (es ++ later) y :=
  ⟨q.text,List.forall_mem_append.mpr ⟨p.issued,q.issued⟩⟩

theorem online {h i o bs rs u k} (p : Online mem x f h i o bs rs es u y k)
    (txt : Text (bytes x)) : Chain mem f h.nonce es y := by
  induction p with
  | start armed valid => exact ⟨txt.move (installed valid armed),by simp⟩
  | next _ run ih =>
    have front := ih.text.move (received run.valid run.cursor run.before.pending)
    exact ih.append (sweep run.path.steps front)

/-- A publication need not reach the end of its sweep. In particular the
entry at a failed ACK is included, but no pending entry is imported. -/
theorem origin {h} (p : Charge.At mem x f h es y) (txt : Text (bytes x)) :
    Chain mem f h.nonce es y := by
  cases p with
  | boundary p => exact online p txt
  | publication p ok _ cut =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,prior,_,pick,_,d,_,rfl⟩ := cut.path
    have base := online p txt
    have front := base.text.move (received ok p.state.2.2.2.2.1 p.state.2.2.1.pending)
    have before := through prior front
    obtain ⟨post,one⟩ := delivered pick d before.text
    exact base.append (before.append ⟨post,List.forall_mem_cons.mpr ⟨one,by simp⟩⟩)

#print axioms initial
#print axioms online
#print axioms origin
#print axioms through
#print axioms sweep
end FormLang.Architecture.ServiceResident.Cleanup
