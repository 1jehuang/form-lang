import FormLang.Architecture.ServiceResidentAbortCut
import FormLang.Architecture.ServiceResidentAbortLocals
import FormLang.Architecture.ServiceResidentAbortWire

/-! After READY or any NEXT, parse one valid batch and check its echoes.
The first refusal shares the physical prefix through the unacknowledged
publication. The controller projection takes the linked failure branch,
returns via the saved stack and wipes the pending rows too. The read
subroutine is abstracted by Locals. This is not serial liveness, a C
refinement or physical erasure. -/
namespace FormLang.Architecture.ServiceResident
open Backend.X64 Sys.KResident ServiceResidentWitnessElf
open ServiceResidentWipe (wipe memory route observe)
open ServicePilotLiveDecode (bytes)
open ServiceResidentCalls (work)
open ServicePilotRecurring (counter)
open Sys.KReady.Progress (Round)

variable {ram : BootByteWalk.Bytes} {x y v z : XSt} {f : Controller.Inputs} {h : Header}
  {input output raw wire bad : Bytes} {bs : List Batch} {rs : List Round} {es pre post : List Entry}
  {s : State} {k : Nat} {b : Batch} {e : Entry}

namespace Abort

/-- After the common near RET the normal wiped-memory observer reports
failure. Even an arbitrary readback oracle cannot turn it into success. -/
structure Shutdown (x v z : XSt) (result : XSt := fail z) : Prop where
  ret : Return.Post z result false
  restored : Callee x (Return.afterRet result)
  refused : let w := Return.afterRet result
    observe resident (route resident (UInt32.ofNat (w.r 0))) (memory (wipe resident (bytes w))) = some 0x11
  noSuccess : let w := Return.afterRet result
    ∀ rd, observe resident (route resident (UInt32.ofNat (w.r 0))) rd ≠ some 0x10
  same : wipe resident (bytes (Return.afterRet result)) = wipe resident (bytes v)
  ready : ServiceResidentPages.Ready resident (wipe resident (bytes (Return.afterRet result)))

/-- The near RET, ECX test and terminal observer are common to the
publication branch, direct intake refusal and both marker loops. -/
theorem shutdown_of_post {w : XSt} (saved : Prologue.Saved x z) (r : Return.Post z w false)
    (eq : wipe resident (bytes z) = wipe resident (bytes v))
    (tables : ServiceResidentPages.Ready resident (wipe resident (bytes v))) :
    Shutdown x v z w := by
  refine ⟨r,Callee.reload saved r,?_,?_,by rw [r.same,eq],by rw [r.same,eq]; exact tables⟩
  · dsimp only
    rw [r.branch, r.same]
    exact r.terminal.status
  · dsimp only
    intro rd
    rw [r.branch]
    exact ServiceResidentWipe.failure Return.wipeCode rd

theorem Cut.shutdown (a : Cut ram x f h es y b pre e post v) (ok : Batch.Valid h s b)
    (l : Locals v z) : Shutdown x v z := by
  obtain ⟨_,_,live,_⟩ := a.ledger
  obtain ⟨r,_,_,eq⟩ := l.restore live.sp a.saved (a.selector.trans (zero ok))
  rw [r.same] at eq
  exact shutdown_of_post (a.saved.transport fun a lo _ => l.off a (.inr lo)) r eq live.terminal.after

/-- The current in-memory publication determines the ticket that failed.
The exact cost counts service slices up to this reply, not the wire or
selector work. -/
structure Failure (ram : BootByteWalk.Bytes) (x : XSt) (f : Controller.Inputs) (h : Header)
    (es : List Entry) (s : State) (y : XSt) (k : Nat) (b : Batch) (wire : Bytes)
    (pre : List Entry) (e : Entry) (post : List Entry) (bad : Bytes) (v : XSt) : Prop where
  trace : Wire h s b wire pre e post bad
  state : Cut ram x f h es y b pre e post v
  mismatch : ∀ rest, bad ≠ Publish.ack v e.frame.owner ++ rest
  numbered : v.m.mem 0x11b400 = (es ++ (pre ++ [e])).length
  count : counter v = ((es ++ (pre ++ [e])).filterMap work).length
  price : Controller.Measured (Controller.start x h) (es ++ (pre ++ [e])) v
    (k + ((pre ++ [e]).map billed).sum)
  exact : k + ((pre ++ [e]).map billed).sum = ((es ++ (pre ++ [e])).map billed).sum
  linked : Traffic.Linked resident ∧ Publish.Sources (Traffic.read resident) ∧
    (resident.extract 0x184a6 0x184c0 == Scheduler.maskBytes &&
     resident.extract 0x1853e 0x18541 == (⟨#[0x41,0x89,0xce]⟩ : ByteArray)) = true ∧
    (resident.extract 0x1877c 0x18784 == (⟨#[0x44,0x89,0xf1,0xe9,0xcc,0xfc,0xff,0xff]⟩ : ByteArray)) = true ∧
    Traffic.rel32 (Traffic.read resident) 0x77f = 0x450
  zero : v.r 14 = 0
  finish : Shutdown x v v
  scratch : ∀ z, Locals v z → Shutdown x v z

private theorem assemble (p : Online ram x f h input output bs rs es s y k)
    (ok : Batch.Valid h s b) (t : Wire h s b wire pre e post bad)
    (a : Cut ram x f h es y b pre e post v) :
    Failure ram x f h es s y k b wire pre e post bad v := by
  obtain ⟨_,hist,live,_⟩ := a.ledger
  have total := p.close.run.measure.append a.meter
  refine ⟨t,a,?_,live.seq.trans (by simpa only [Nat.zero_add] using hist.numbers.1),?_,total,?_,
    ⟨Publish.linked.1,Publish.linked.2,siteMask,site⟩,a.selector.trans (zero ok),a.shutdown ok (.refl v),
    fun _ l => a.shutdown ok l⟩
  · rw [a.ticket]; exact t.miss
  · simp only [a.meter.count,p.close.invoked,List.filterMap_append,List.length_append]
  · rw [p.close.price_exact.1,← billed_total es]
    simp only [List.map_append,List.sum_append]

end Abort

/-- Exactly the failed turns after valid packet intake. Wire.unique fixes
the failing occurrence even with repeated identical input. The prior
Online proof needs neither a stop request nor a future turn. -/
theorem Online.refused_ack (p : Online ram x f h input output bs rs es s y k)
    (parsed : readBatch h s raw = some (b,wire)) :
    readTurn h s raw = none ↔ ∃ pre e post bad v,
      Abort.Failure ram x f h es s y k b wire pre e post bad v := by
  rw [Abort.wire_iff parsed]
  constructor
  · rintro ⟨pre,e,post,bad,t⟩
    have ok := (readBatch_iff.mp parsed).1
    obtain ⟨v,a⟩ := Abort.cut p ok t.entries t.refused
    exact ⟨pre,e,post,bad,v,Abort.assemble p ok t a⟩
  · rintro ⟨pre,e,post,bad,_,a⟩
    exact ⟨pre,e,post,bad,a.trace⟩

#print axioms Abort.shutdown_of_post
#print axioms Abort.Cut.shutdown
#print axioms Online.refused_ack
end FormLang.Architecture.ServiceResident
