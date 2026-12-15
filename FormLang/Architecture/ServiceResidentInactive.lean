import FormLang.Architecture.ServiceResidentLoop
import FormLang.Architecture.ServicePilotPeerIdle

/-! The second token stays disabled at the boundaries of resident deliveries,
scheduler sweeps and whole turns. The initial zero is supplied by the caller. -/
namespace FormLang.Architecture.ServiceResidentWitnessElf.Controller
open Backend.X64 Sys.KResident

section
open ServiceResidentStage

/-- Replay just the spill suffix after the copy. The handoff's high-memory
frame alone does not cover the other token. -/
private theorem spills {y : XSt} (sp : y.r RSP = 0x11af90) :
    ∃ c, ServiceResidentStage.Trace 0x11e6e8 y 0x10040f c 10 ∧ c.m.mem 0x113000 = y.m.mem 0x113000 := by
  refine ⟨_, .step sites.base rfl (.step sites.arg rfl (.step sites.len rfl (.step sites.gas rfl
    (.step sites.shr rfl (.step sites.save9 rfl (.step sites.ptr rfl (.step sites.save8 rfl
    (.step sites.save10 rfl (.step sites.call rfl .done))))))))), ?_⟩
  unfold XSt.r RSP at sp
  simp [Op.exec,exec1,Addr.eval,x86_mov,XSt.r,XSt.set,XSt.setM,sp,RSP,X86.upd,cell,W64]

private theorem staged {i q x c} (p : Paid i q x) (sp : x.r RSP = 0x11af90)
    (h : Handoff q x c) : c.m.mem 0x113000 = x.m.mem 0x113000 := by
  obtain ⟨y,path,cp⟩ := copy p
  obtain ⟨w,tail,keep⟩ := spills ((cp.regs RSP (by decide) (by decide)).trans sp)
  rw [(h.path.unique (path.trans tail)).1,keep,cp.keep _ (.inl (by decide))]
end

private theorem executed {q c scratch mem gf u z out n}
    (e : ServicePilotNormal.Execution resident q c scratch mem gf u z out n) :
    out.m.mem 0x113000 = c.m.mem 0x113000 := by
  have r := e.run
  have endpoint : ServicePilotRetirement.Endpoint resident q (ServicePilotNormal.guest resident c u) z :=
    ⟨r.int,r.ready,r.stack,r.cr3,r.preserved _ (by decide),r.preserved _ (by decide),
      fun a ha => r.preserved a (by omega),r.answer,r.canonical⟩
  have small := Nat.le_trans (Nat.le_of_eq (e.start.prepared.len.symm.trans e.start.entry.len))
    e.start.entry.small
  refine (ServicePilotPeerIdle.at_endpoint resident_checks e.start.context endpoint e.exit).trans
    ((r.preserved 0x113000 (by decide)).trans ?_)
  have view (b : ByteArray) (x : XSt) (req : ServicePilotFrame.Request) (v : Sys.X86Trap.St) (a : Nat) (ha : ¬ ServicePilotKeptMasked.Masked a) :
      (ServicePilotFrameMachine.user b x req v).m.mem a =
      (ServicePilotFrame.build x req).m.mem a :=
    ServicePilotIretReady.view_off ha
  exact (view resident (ServicePilotCallerFrame.before c) (ServicePilotEnter.request c) u 0x113000 (by decide)).trans ((ServicePilotRecordLink.build_frame _ _ small _ (by decide)).trans
    (e.start.saved.below _ (by decide) (by decide) (by decide)))

private theorem reset {q x c scratch mem gf u z out n y}
    (e : ServicePilotNormal.Execution resident q c scratch mem gf u z out n)
    (d : ServiceResidentReset.Complete q x c out y) :
    (ServicePilotRestoreRaw.raw y c.m.mem).m.mem 0x113000 = c.m.mem 0x113000 := by
  have s := e.exit.terminal.toSupervisor
  have r := ServicePilotRecurring.retained resident_checks e
  have live : BootCacheLive.Live resident .a out.m :=
    ⟨s.live.certified,r.tables,by rw [X86.root,r.cr3]; exact s.live.activeRoot⟩
  have p := ServicePilotResetHits.fills_preserved live r.psc (ServiceResidentReset.pages (out.r RSP))
  refine (ServicePilotRestoreRaw.off _ _ (by decide)).trans ((d.post.frame _ ?_).trans
    ((p.off _ ?_).trans (executed e)))
  · intro h; have := (d.post.stack.ranges _ h).2.2; omega
  · intro t; cases t <;> simp only [ServicePilotDenied.TableByte, Sys.KBootPages.root] <;> omega

private theorem delivery_frame {ram f nonce n s t fs x e y k}
    (d : Delivery ram f nonce n s t fs x e y k) : y.m.mem 0x113000 = x.m.mem 0x113000 := by
  have row := d.before.pending.rows e.frame (.head _)
  have keep := Admission.frame x row.owner 0x113000 (.inl (by decide))
  have sp : (Admission.issue x e.frame.owner).r RSP = 0x11af90 := by
    rw [← d.before.sp,Admission.issue]; cases Admission.choose x e.frame.owner <;> rfl
  have path := d.path
  generalize h : Admission.choose x e.frame.owner = a at path
  generalize e.response = r at path
  cases path with
  | reject | cancel => exact keep
  | invoke hand run done =>
    exact (reset run done).trans ((staged (Admission.paid row h).1 sp hand).trans keep)

theorem Delivery.idle {ram f nonce n s t fs x e y k}
    (d : Delivery ram f nonce n s t fs x e y k) (off : x.m.mem 0x113000 = 0) :
    y.m.mem 0x113000 = 0 := (delivery_frame d).trans off

private theorem scheduled {x y} (frame : Scheduler.Frame x y) :
    y.m.mem 0x113000 = x.m.mem 0x113000 :=
  frame.keep _ (by unfold Scheduler.GP; decide) (by unfold Scheduler.Private; decide)

theorem Delivery.complete_idle {ram f nonce n s t fs x e y k}
    (d : Delivery ram f nonce n s t fs x e y k) (off : x.m.mem 0x113000 = 0) :
    (complete y e.frame.owner).m.mem 0x113000 = 0 :=
  (scheduled (Scheduler.advance_frame _)).trans ((d.output.frame _ (by decide)).trans
    ((d.clearSlot.keep.frame _ (.inl (by decide))).trans (d.idle off)))

theorem Sweep.idle {ram f nonce last x cs es z ops a k}
    (run : Sweep ram f nonce last x cs es z ops a k) (off : x.m.mem 0x113000 = 0) :
    z.m.mem 0x113000 = 0 := by
  induction run with
  | stop _ miss => exact (scheduled miss.call.frame).trans off
  | step _ pick _ d _ ih => exact ih (d.complete_idle ((scheduled pick.frame).trans off))

theorem TurnRun.idle {ram f h s x b r y k}
    (run : TurnRun ram f h s x b r y k) (off : x.m.mem 0x113000 = 0) :
    y.m.mem 0x113000 = 0 := by
  have mem := (Intake.load run.valid run.cursor run.before.pending).2.2
  exact run.path.steps.idle ((scheduled (Scheduler.activate_frame _ _)).trans
    ((mem _ (.inl (by decide))).trans off))

theorem Loop.idle {ram f h s x bs rs es z ops a k}
    (run : Loop ram f h s x bs rs es z ops a k) (off : x.m.mem 0x113000 = 0) :
    z.m.mem 0x113000 = 0 := by
  induction run with
  | stop => exact off
  | turn first _ ih => exact ih (first.idle off)

#print axioms Delivery.idle
#print axioms Sweep.idle
#print axioms Loop.idle
end FormLang.Architecture.ServiceResidentWitnessElf.Controller
