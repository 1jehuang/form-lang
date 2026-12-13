import FormLang.Architecture.BootExitContext
import FormLang.Backend.X64GuestRetAccess
import FormLang.Architecture.BootSerialAccess

/-! # Two real exit paths on one dispatch history

`ExitAt` refers to the exact IRQ supplied by the scheduler history. The
history and guest share physical memory at the modeled privilege crossing.
We do not assume a received value, a successful keep decision, or a job
order. Completion order is observable: B then A fails the paired host ABI.
This still assumes that both post-yield paths complete uninterrupted and
that the working supervisor translation context is established at both exits.
-/
namespace FormLang.Architecture.ServiceRetirement
open Backend.X64 Guest BootNativeExecution BootReportHistory ServiceCertificate
open ServiceHandoff ServiceExitGate

structure ExitAt (b : Image) (i : Bool) (irq : XSt) where
  x : XSt
  y : XSt
  z : XSt
  n : Nat
  start : Call.Start b (jobId i) x
  shim : Shim.Run (Shim.region b) 0x200002 x 0x200050 y 12
  path : XSteps Invoke.program 0 y Low.Wrapper.exitPC z n
  kernel : XSt
  user : Sys.X86Trap.St
  cs : user.cs = 0x23
  gf : Nat → Nat
  ctx : ContextAt b i (supervisor kernel (Exit.publish (exec1 .ret z)))
  entered : BootIDT.invoke b 129 true (supervisor kernel (Exit.publish (exec1 .ret z))) i
    (BootTSS.setStack (BootTSS.planned b i) user) gf = some irq

variable {b : Image} {uart : Receipt.Bytes}

theorem ExitAt.effect {i irq} (e : ExitAt b i irq) (ok : ServiceCapstone.check b = some uart)
    (code : Exit.check b) : BootInterrupt.decision irq i = false ∧
    ∀ ra, BootTraceSample.sample irq ra = Receipt.exitFrame (address i) (answer b (jobId i)) := by
  have cert := (gate (ServicePolicy.admission_iff.mp (ServiceCapstone.accepted ok).1).1).1
  obtain ⟨t,w,sel,hit,_,off,frame⟩ := delivered ok code e.start e.shim e.path e.kernel e.user e.cs e.gf e.ctx
  rw [BootTSS.selected cert] at sel
  cases sel
  rw [e.entered] at hit
  cases hit
  exact ⟨off,frame⟩

/-- The very RET preceding publication follows the private stack translation.
The slot-byte and RX facts refer to the actual `last` state, not an unrelated
warm witness. -/
theorem ExitAt.ret {i irq} (e : ExitAt b i irq) (ok : ServiceCapstone.check b = some uart)
    (root : e.x.m.cr3 = Sys.KBootPages.jobCR3 b (jobId i)) :
    RetAccess.Certified b (jobId i) e.z := by
  obtain ⟨valid,shim,_⟩ := ServicePolicy.admission_iff.mp (ServiceCapstone.accepted ok).1
  have h := inputs valid (jobId i)
  obtain ⟨v,run,post⟩ := Shim.stage h shim e.start.ready e.start.ptr e.start.rsp
  have eq := ServiceHandoff.deterministic run e.shim
  subst v
  exact RetAccess.certify h shim e.start root post e.path

/-- The exit relation is inhabited for either job. Use the actual selected
CR3 and payload from the checked image, not a supplied output or stack word. -/
theorem warm {i} (ok : ServiceCapstone.check b = some uart) (code : Exit.check b)
    (u : Sys.X86Trap.St) (cs : u.cs = 0x23) (gf : Nat → Nat) :
    ∃ irq, ∃ e : ExitAt b i irq, e.x = BootExitContext.user b i ∧ RetAccess.Certified b (jobId i) e.z ∧
      BootInterrupt.Incoming irq i ∧ BootInterrupt.decision irq i = false ∧
      e.n + 1 ≤ 95 * (job b (jobId i)).code.length + 76 ∧
      ∀ ra, BootTraceSample.sample irq ra = Receipt.exitFrame (address i) (answer b (jobId i)) := by
  have cert := (gate (ServicePolicy.admission_iff.mp (ServiceCapstone.accepted ok).1).1).1
  obtain ⟨y,z,n,stage,path,bound,ctx⟩ := BootExitContext.complete ok code i
  obtain ⟨t,w,sel,hit,incoming,off,frame⟩ := delivered ok code (BootExitContext.start b i)
    stage path (BootExitContext.kernel b i) u cs gf ctx
  rw [BootTSS.selected cert] at sel
  cases sel
  let e : ExitAt b i w := ⟨_,y,z,n,BootExitContext.start b i,stage,path,_,u,cs,gf,ctx,hit⟩
  have cr : e.x.m.cr3 = Sys.KBootPages.jobCR3 b (jobId i) := by
    have pages := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp cert).1).1
    simp only [Sys.KBootPages.accept,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at pages
    exact (pages.2 (jobId i) (by cases i <;> simp [jobId,Sys.KBootQuota.job])).symm
  exact ⟨w,e,rfl,e.ret ok cr,incoming,off,bound,frame⟩

variable {length : Nat} {h : History length}

/-- Same IRQ samples and same linked output program on both sides. -/
theorem ordered_iff (ok : ServiceCapstone.check b = some uart) (code : Exit.check b)
    (irq : BootIRQBudget.Trace h) (ra : Nat → Nat)
    (loaded : ∀ i, i < length → BootTraceSample.Metadata (irq.irq i) (h.caller i) b)
    {j k} (lt : j < k) (last : k < length)
    (one : ExitAt b (h.caller j) (irq.irq j)) (two : ExitAt b (h.caller k) (irq.irq k)) :
    let s := ServiceHistory.actual ok irq ra loaded
    h.Finished ∧ h.caller j ≠ h.caller k ∧
    ((Receipt.program b).map (fun p => BootFaultPolicy.run p s.frames) = some (uart,.halt 16) ↔
      h.caller j = false) := by
  intro s
  have first := Nat.lt_trans lt last
  have a := one.effect ok code
  have d := two.effect ok code
  have off := (irq.decision j first).trans a.1
  have off' := (irq.decision k last).trans d.1
  have pair := stops_eq lt last off off'
  have distinct := BootIRQBudget.Trace.no_retry lt last off
  refine ⟨finished_iff.mpr ⟨j,k,pair⟩,distinct,?_⟩
  rw [ServiceHistory.accepts ok s]
  constructor
  · rintro ⟨n,m,ids,caller,_⟩
    rw [pair] at ids
    have eq := (List.cons.inj ids).1
    exact eq.symm ▸ caller
  · intro left
    have right : h.caller k = true := by
      cases g : h.caller k with
      | false => exact False.elim (distinct (left.trans g.symm))
      | true => rfl
    have event (i : Nat) (e : ExitAt b (h.caller i) (irq.irq i)) :
        s.terminal i ∧ s.value i = answer b (jobId (h.caller i)) := by
      have eq : s.frame i = Receipt.exitFrame (address (h.caller i)) (answer b (jobId (h.caller i))) :=
        (e.effect ok code).2 (ra i)
      unfold Samples.terminal Samples.value
      rw [eq]
      exact ⟨⟨(exit_observation _ _).1,(exit_observation _ _).2.1⟩,(exit_observation _ _).2.2⟩
    obtain ⟨ta,va⟩ := event j one
    obtain ⟨td,vd⟩ := event k two
    rw [left] at va
    rw [right] at vd
    have probe := ServiceCapstone.accepted ok
    exact ⟨j,k,pair,left,ta,td,va,vd.trans
      (ServicePolicy.peer_reply (ServicePolicy.admission_iff.mp probe.1).1 probe.2.1)⟩

end FormLang.Architecture.ServiceRetirement
