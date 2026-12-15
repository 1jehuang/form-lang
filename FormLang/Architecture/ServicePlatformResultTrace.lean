import FormLang.Architecture.ServicePlatformContinueOrigin
import FormLang.Architecture.ServicePlatformContinueReturn
import FormLang.Architecture.ServicePlatformResultStatus

/-! The second invocation follows the actual delayed B return after A's reset.
The common byte runner consumes exactly 62 body instructions, the RET, two
ordered stores, and decodes INT 129. Interrupt delivery is separate. -/
namespace FormLang.Architecture.ServicePlatformResultTrace
open Backend.X64 Backend.X64ShippedAccept BootByteWalk
open ServicePlatformFirstResume (Output)
open ServicePlatformIntRun (Event)
open ServicePlatformContinueKeep (memory)
open ServicePlatformContinueCall (Entered)
open ServicePlatformContinueReturn (Outcome)
open ServicePlatformShimReturn (publish)
open ServicePlatformInvokePost (putAt postAt)
open ServicePlatformResultKeep (State protect)
open ServicePlatformResultStatus (pair off)
open ServicePlatformInvokeStep (Live Keeps run fetch)
open ServicePlatformInvokeFuel (attempt)
open ServicePlatformInvoke (finish)
open Guest.Fetch (rip)

variable {B : Nat} {lsr : Nat → Nat} {p : ServiceRun.Pair staged B lsr} {v zr : XSt}
  {a : Event} {scratch : Sys.X86Trap.St} {b : Output}
  {z y : XSt} {m : Bytes}

structure Pending (p : ServiceRun.Pair staged B lsr) (v zr : XSt) (a : Event)
    (z y : XSt) (m : Bytes) : Prop where
  start : Live z (memory zr) .b
  outcome : Outcome zr z y
  trace : ServicePlatformInvokeBody.Body .b 62 p.d.guest.x z y (memory zr) m
  returned : attempt 62 0x200050 z (memory zr) = some (0x200039,exec1 .ret y,m)
  done : finish 62 z (memory zr) = some (0x200044,publish y,postAt .b m)
  first : State v zr a (putAt .b m 0 1)
  final : State v zr a (postAt .b m)
  values : pair m = (0,1) ∧ pair (putAt .b m 0 1) = (1,1) ∧ pair (postAt .b m) = (1,255)
  result : pair (postAt .b m) = ((publish p.d.guest.z).m.mem (Placement.dataPA .b),
    (publish p.d.guest.z).m.mem (Placement.dataPA .b + 8))

theorem complete (c : Entered p v zr a scratch b z) (r : Outcome zr z y) :
    ∃ m, Pending p v zr a z y m := by
  have h := ServicePlatformContinueWarm.live c.resumed
  have start : Live z (memory zr) .b := ServicePlatformInvokeEntry.live_at h c.trace
    (ServicePlatformContinueKeep.text c.resumed) c.entry c.words
  obtain ⟨m,l⟩ := ServicePlatformInvokeBody.trace c.entry r.run start r.ret c.write c.ptr
    (ServicePlatformContinueOrigin.saved c)
  have ret : attempt 62 0x200050 z (memory zr) = some (0x200039,exec1 .ret y,m) := by
    rw [attempt,l.body]; exact l.ret
  refine ⟨m,start,r,l,ret,?_,protect c (fun j hj => (off l.keeps j hj).2.1),
    protect c (fun j hj => (off l.keeps j hj).2.2),ServicePlatformResultStatus.status c.page l.keeps,?_⟩
  · rw [finish,ret]; exact l.ordered.finish_eq
  · obtain ⟨one,two,_⟩ := ServicePlatformContinueReturn.matched p r
    exact Prod.ext ((l.words _ (by decide) (by decide)).trans one)
      ((l.words _ (by decide) (by decide)).trans two)

theorem Pending.fuel (h : Pending p v zr a z y m) (n : Nat) :
    (finish n z (memory zr)).isSome ↔ n = 62 := by
  constructor
  · intro ok
    apply (ServicePlatformInvokeFuel.exact_length h.returned).mp
    cases eq : attempt n 0x200050 z (memory zr) with
    | none => simp [finish,eq] at ok
    | some => rfl
  · rintro rfl; rw [h.done]; rfl

/-- Every body cut, including the pending RET, retains the entire A wipe,
B admission, both saved frames and all exterior bytes on the same schedule. -/
theorem cut (c : Entered p v zr a scratch b z) (r : Pending p v zr a z y m)
    (k : Nat) (le : k ≤ 62) :
    ∃ j u w i, XSteps Invoke.program 0 z j u k ∧
      run k 0x200050 z (memory zr) = some (rip j,u,w) ∧ Live u w .b ∧
      Keeps (memory zr) w .b ∧ State v zr a w ∧ fetchX Invoke.program j = some i ∧
      fetch (rip j) u w = some (withRel (relAt Invoke.program j.toNat i) i,blen i,w) ∧
      (k < 62 → i ≠ .ret) ∧ run (62-k) (rip j) u w = some (rip Guest.Low.Wrapper.exitPC,y,m) := by
  obtain ⟨j,u,w,i,path,run₁,h,keep,tail⟩ :=
    ServicePlatformInvokeBody.cut c.entry r.outcome.run r.start r.trace.body k le
  exact ⟨j,u,w,i,path,run₁,h,keep,protect c (fun j hj => (off keep j hj).1),tail⟩

#print axioms complete
#print axioms Pending.fuel
#print axioms cut
end FormLang.Architecture.ServicePlatformResultTrace
