import FormLang.Architecture.ServiceResident
import FormLang.Architecture.ServiceResidentDispatchStack
import FormLang.Architecture.ServiceResidentLastPoll

/-! Preserve the six spills and actual near-return value across all the
scheduled service calls, then perform the linked final-byte and RET effects.
The status is obtained from the successful supply, not assumed of an
unrelated state. The pointer at that cut and non-serial controller work
remain projections. No C reachability or physical erasure is inferred. -/
namespace FormLang.Architecture.ServiceResident
open Backend.X64 Sys.KResident ServiceResidentWitnessElf
open Controller (Loop Sweep TurnRun Inputs)
open Sys.KReady.Progress (Round)
open Prologue (Saved)
open ServicePilotLiveDecode (bytes)

variable {ram : BootByteWalk.Bytes} {f : Inputs} {x y z : XSt} {h : Header}
  {es : List Entry} {bs : List Batch} {rs : List Round}
  {s u : State} {ops : List Traffic.Op} {k a : Nat} {input output : Bytes}

private theorem moved (p : Scheduler.Frame x y) (saved : Saved z x) : Saved z y :=
  saved.transport fun a lo hi => p.keep _ (by unfold Scheduler.GP; omega)
    (by unfold Scheduler.Private; omega)

private theorem sweep {last nonce cs} (run : Sweep ram f nonce last x cs es y ops a k)
    (saved : Saved z x) : Saved z y := by
  induction run with
  | stop _ miss => exact moved miss.call.frame saved
  | @step x u v _ m c cs e es _ _ _ _ _ _ _ _ pick _ d _ ih =>
    apply ih
    apply moved (Scheduler.advance_frame _)
    have hi := (d.before.pending.rows _ (.head _)).owner
    have frame := d.path.saved hi d.before.sp
    apply (moved pick.frame saved).transport
    intro a low top
    exact (d.output.frame a (by omega)).trans ((d.clearSlot.keep.frame _ (by omega)).trans
      (frame _ (by rw [d.before.sp]; exact low) top))

private theorem loop (run : Loop ram f h s x bs rs es y ops a k)
    (saved : Saved z x) : Saved z y := by
  induction run with
  | stop => exact saved
  | @turn s x y w b _ _ _ _ _ _ _ _ t _ ih =>
    apply ih
    apply sweep t.path.steps
    apply moved (Scheduler.activate_frame _ _)
    have keep := (Intake.load t.valid t.cursor t.before.pending).2.2
    exact saved.transport fun a lo hi => keep _ (by omega)

theorem Execution.saved (run : Execution ram x f input output h bs es u rs y k) : Saved x y := by
  apply loop run.run.steps
  have frame := (Prologue.installed ram x h).2.2.2.2
  exact frame.transport fun a lo hi => Scheduler.install_frame _ _ (by unfold Scheduler.GP; omega)

structure Callee (x w : XSt) : Prop where
  sp : w.r RSP = 0x11b020
  rbx : w.r 3 = x.r 3 % W64
  rbp : w.r 5 = x.r 5 % W64
  r12 : w.r 12 = x.r 12 % W64
  r13 : w.r 13 = x.r 13 % W64
  r14 : w.r 14 = x.r 14 % W64
  r15 : w.r 15 = x.r 15 % W64

private theorem reload {w : XSt} {clean : Bool} (saved : Saved x y) (r : Return.Post y w clean) :
    Callee x (Return.afterRet w) := by
  obtain ⟨b,p,t,u,v,w⟩ := r.reloads
  exact ⟨r.sp,b.trans saved.rbx,p.trans saved.rbp,t.trans saved.r12,
    u.trans saved.r13,v.trans saved.r14,w.trans saved.r15⟩

open ServicePilotWirePoll (Status)
open Return (sample sent afterRet)
open ServiceResidentWipe (wipe observe memory route)

def returnState (y : XSt) (v : UInt8) := (sent (sample y v)).set 1 1

/-- Completion at the real saved return PC, not just a wipe with a
caller-supplied success flag. The schedule ends in the same value placed
on the data port. There is no subsequent serial operation. -/
structure Shutdown (x y : XSt) (ops : List Traffic.Op) (status : Status) (j : Nat) : Prop where
  pos : 0 < j
  final : ∃ pre i, ops = pre ++ [.tx (bytes y 0x11b407)] ∧
    Traffic.Walk status 0 pre i true pre ∧ Traffic.Poll status i (.tx (bytes y 0x11b407)) j true
  out : Return.tail (sample y (status (j-1))) =
    some (some (0x3f8,(bytes y 0x11b407).toNat),returnState y (status (j-1)))
  ret : Return.Post (sample y (status (j-1))) (returnState y (status (j-1))) true
  restored : Callee x (afterRet (returnState y (status (j-1))))
  complete : let w := afterRet (returnState y (status (j-1)))
    observe resident (route resident (UInt32.ofNat (w.r 0))) (memory (wipe resident (bytes w))) = some 0x10
  ready : ServiceResidentPages.Ready resident (wipe resident (bytes (afterRet (returnState y (status (j-1))))))

theorem Execution.shutdown {status B D j} (run : Execution ram x f input output h bs es u rs y k)
    (cap : B ≤ 1000000) (env : Traffic.Supply status B D 0 (Traffic.schedule h bs) j) :
    Traffic.Completion status B D j h bs input output ∧ Shutdown x y (Traffic.schedule h bs) status j := by
  obtain ⟨pos,ready,pre,eq,i,path,poll⟩ := Return.last_poll run.wire cap env run.run.live.seq
  have saved : Saved x (sample y (status (j-1))) := run.saved.transport (fun _ _ _ => rfl)
  obtain ⟨out,ret⟩ := Return.done (x := sample y (status (j-1))) run.run.live.sp saved.ra ready
  refine ⟨Traffic.session_progress run.wire cap env,pos,⟨pre,i,eq,path,poll⟩,
    out,ret,reload saved ret,ret.success.mpr rfl,?_⟩
  rw [returnState,ret.same]; exact run.run.terminal.after

/-- At the XOR failure site with the same surviving frame, a failed
controller cannot report clean success. This is a cut, not a claim that
an arbitrary device failure reaches that site. -/
theorem Execution.failed (run : Execution ram x f input output h bs es u rs y k) :
    Return.Post y (y.set 1 0) false ∧ Callee x (afterRet (y.set 1 0)) ∧
      observe resident false (memory (wipe resident (bytes y))) = some 0x11 := by
  have post := Return.failed run.run.live.sp run.saved.ra
  exact ⟨post,reload run.saved post,post.terminal.status⟩

/-- Nonvacuity for every accepted transcript. A concrete, immediately
ready port uses exactly one LSR sample per data byte, including DONE. -/
theorem Execution.immediate (run : Execution ram x f input output h bs es u rs y k) :
    Shutdown x y (Traffic.schedule h bs) (fun _ => 0x21) (input.length + output.length) := by
  obtain ⟨j,env⟩ := Traffic.uniform (ServicePilotWirePoll.immediate 0) 0 (Traffic.schedule h bs)
  obtain ⟨c,finish⟩ := run.shutdown (by decide) env
  have le : Traffic.idles (Traffic.schedule h bs) ≤ (Traffic.schedule h bs).length :=
    List.filter_sublist.length_le
  rw [run.traffic.idle,run.traffic.data] at le
  have low := c.min
  have high := c.max
  unfold Traffic.pollLimit at high
  rwa [show input.length + output.length = j by omega]

#print axioms Execution.immediate
#print axioms Execution.saved
#print axioms Execution.shutdown
#print axioms Execution.failed
end FormLang.Architecture.ServiceResident
