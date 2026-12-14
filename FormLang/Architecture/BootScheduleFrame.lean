import FormLang.Architecture.ServiceContinuity

/-! A's terminal dispatch between the two jobs, including the actual
wrapper and post-RET reload. The supervisor is responsible for entering
with the three argument pointers, the current job stack and identity hits.
No post-call memory preservation or choice of the next token is assumed. -/
namespace FormLang.Architecture.BootScheduleFrame
open Backend.X64 Dispatch BootPair BootWrapped BootCallSite
open Sys.KBootPages (privateByte)

def Protected (a : Nat) := privateByte .a a ∨ privateByte .b a ∨
  (∃ d ∈ [8,16,24,32], a = token true + d)

private theorem apart {a} (h : Protected a) :
    (a < stack false - 48 ∨ stack false + 8 ≤ a) ∧
    a ≠ stack false ∧ a ≠ 8 * slot false ∧ a ≠ 8 * result := by
  have positions : stack false = 0x10cf48 ∧ 8*slot false = 0x109000 ∧ 8*result = 0x101130 := by decide
  have upper : token true = 0x113000 := by decide
  rcases h with a|b|⟨d,hd,rfl⟩
  · change 0x107000 ≤ _ ∧ _ < 0x109000 at a; omega
  · change 0x111000 ≤ _ ∧ _ < 0x113000 at b; omega
  · have : 8 ≤ d := by simp at hd; omega
    omega

theorem reload_mem {z : XSt} {site : Site} (hit : Low.Hit z.m site.reload false) :
    (reload site z).m.mem = z.m.mem := by
  let a := (exec1 .ret z).set 0 site.reload
  have eq : a.m.reg 0 = site.reload := rfl
  have tr := Low.translate (m := a.m) (a := site.reload) (w := false) hit
  change (exec1 (.ld 0 0) a).m.mem = z.m.mem
  simp only [exec1,x86,X86.step,eq,tr]; rfl

/-- Every completed linked wrapper run preserves all private cells and B's
immutable metadata, including when the return slot and save slots are dirty. -/
theorem frame {x z : XSt} {k} (h : Ready x false false)
    (run : XSteps program 0 (issue service x) 24 z k) {a} (own : Protected a) :
    (reload service z).m.mem a = x.m.mem a := by
  obtain ⟨args,e,sv,_,mem,read⟩ := prepare h
  obtain ⟨_,sp,_⟩ := issued h
  obtain ⟨w,path,stop,_,_,_,_,cells,hits⟩ := Low.wrapped e _ sv
  obtain ⟨rfl,_⟩ := ret_det stop run path
  obtain ⟨out,ns,nc,nd⟩ := apart own
  have safe : Low.Outside (issue service x) a := by rw [Low.Outside,sp]; exact out
  have cur : (issue service x).r 7 = slot false := args.1
  have dest : (issue service x).r 1 = result := args.2.2.2
  rw [reload_mem (site := service) (hits _ _ read),cells _ safe,Low.writes,cur,dest,mem]
  simp [X86.upd,ns,nc,nd]

theorem successor {b : ByteArray} {x : XSt} (cert : PairedImage.accept b)
    (h : Ready x false false) (live : x.m.mem (8 * slot true) = token true)
    (ready : BootSecondEntry.Ready b x.m.mem) :
    ∃ z k, XSteps program 0 (issue service x) 24 z k ∧
      (reload service z).r 0 = token true ∧ nextPC service z = service.resumePC ∧
      BootSecondEntry.Ready b (reload service z).m.mem ∧
      ∀ p, privateByte .a p → Scrub.Low.byte (reload service z) p = Scrub.Low.byte x p := by
  obtain ⟨c,dc,_,_,z,run,_,_,_,ret,branch,pick⟩ := BootCallSite.execute cert h
  rw [(linked cert).1] at dc
  cases dc
  have selected : (Low.view z).mem result = token true := by
    change (Low.view z).mem result = BootDispatch.pick _ (x.m.mem (8*slot true)) at pick
    rw [pick,live]; rfl
  refine ⟨z,_,run,ret.trans selected,?_,ready.transport ?_ ?_,?_⟩
  · rw [branch,selected]; rfl
  · intro j hj
    apply frame h run
    right; left
    simp [Placement.dataPA,privateByte,Sys.KBootPages.root]; omega
  · intro d hd; exact frame h run (.inr (.inr ⟨d,hd,rfl⟩))
  · intro p hp
    have cellp : privateByte .a (cell p) := by unfold cell privateByte at *; omega
    unfold Scrub.Low.byte
    rw [frame h run (.inl cellp)]

end FormLang.Architecture.BootScheduleFrame

namespace FormLang.Architecture.BootScheduleFrame
open Backend.X64 BootPair BootWrapped BootCallSite ServiceCertificate ServiceRetirement

/-- ABI staging at the call site reuses the supervisor translation witness,
not its original memory. All physical RAM comes from the supplied state. -/
def caller (b : Image) (m : Nat → Nat) : XSt :=
  let x := BootImageEntry.prepare b
  { x with df := false, m := { x.m with mem := m, reg := (fun r =>
      if r = 7 then token false else if r = 6 then token true else
      if r = RSP then stack false + 8 else 0) } }

private theorem hit_frame {m : X86.MSt} {n r a w} (hit : Dispatch.Low.Hit m a w) :
    Dispatch.Low.Hit { m with mem := n, reg := r } a w := hit

theorem caller_ready {b m} (ok : PairedImage.accept b) : Ready (caller b m) false false := by
  obtain ⟨_,tr,st⟩ := BootImageEntry.admitted ok
  have read := (BootImageEntry.metadata ok).2.2
  generalize hx : BootImageEntry.prepare b = x at tr st read
  have eq : caller b m = { x with df := false, m := { x.m with mem := m, reg := (fun r =>
      if r = 7 then token false else if r = 6 then token true else
      if r = RSP then stack false + 8 else 0) } } := by rw [← hx]; rfl
  rw [eq]
  refine ⟨rfl,rfl,rfl,rfl,rfl,fun w => hit_frame (st false w),hit_frame (tr.slots false true),
    hit_frame (tr.slots true false),?_⟩
  intro w; cases w
  · exact hit_frame read
  · exact hit_frame tr.dest

theorem still_live {b uart a} (ok : ServiceCapstone.check b = some uart)
    (e : ExitAt b false a) (init : e.x.m.mem (8*slot true) = token true) :
    a.m.mem (8 * slot true) = token true := by
  obtain ⟨valid,shim,_⟩ := ServicePolicy.admission_iff.mp (ServiceCapstone.accepted ok).1
  have cert := (gate valid).1
  let s := ServiceExitGate.supervisor e.kernel (Guest.Exit.publish (exec1 .ret e.z))
  let u := BootTSS.setStack (BootTSS.planned b false) e.user
  have hit := BootIDT.delivers cert .exit s false u e.gf
  rw [BootGate.run_correct cert (show u.cs = 0x23 from e.cs)
    (BootTSS.stack cert (BootTSS.selected cert false) e.user).1] at hit
  have eq := Option.some.inj (e.entered.symm.trans hit)
  have kept := BootSecondEntry.above_stack valid shim e.start e.shim e.path (8*slot true) (by decide)
  have raw : s.m.mem (8*slot true) = token true := kept.trans init
  rw [eq]
  exact Eq.trans (b := s.m.mem (8*slot true)) (by rfl) raw

theorem live_after_irq {b uart a} (ok : ServiceCapstone.check b = some uart)
    (e : ExitAt b false a) (init : e.x = BootExitContext.user b false) :
    a.m.mem (8 * slot true) = token true := by
  apply still_live ok e
  rw [init]
  have cert := (gate (ServicePolicy.admission_iff.mp (ServiceCapstone.accepted ok).1).1).1
  exact (PairedImage.initialization cert (fun _ => 0)).1 true

theorem live_after_reset {b a y} (live : (XSt.m a).mem (8*slot true) = token true)
    (effect : Scrub.Low.Result .a (ServiceContinuity.resetAt b false a) y) :
    y.m.mem (8*slot true) = token true := by
  have high : Scrub.Low.stack .a ≤ 8*slot true ∧ 8*(Scrub.Low.first .a+1024) ≤ 8*slot true := by decide
  rw [effect.frame _ (.inr high.1) (by intros; omega)]
  exact (Scrub.Low.resetMemory_high _ (by decide : Placement.dataPA .b ≤ 8*slot true)).trans live

/-- A's actual INT 129 exit and reset feed the dispatcher: B's token is
selected from, and B's inputs survive in, the RAM left by A's reset, not a
fresh image. The only premises are the admitted image, A's exit run from the
initial user context and the reset effect on that exit's IRQ state. -/
theorem inherited {b uart a y} (ok : ServiceCapstone.check b = some uart)
    (e : ExitAt b false a) (init : e.x = BootExitContext.user b false)
    (effect : Scrub.Low.Result .a (ServiceContinuity.resetAt b false a) y) :
    ∃ z k, XSteps Dispatch.program 0 (issue service (caller b y.m.mem)) 24 z k ∧
      (reload service z).r 0 = token true ∧ nextPC service z = service.resumePC ∧
      BootSecondEntry.Ready b (reload service z).m.mem ∧
      ∀ p, Sys.KBootPages.privateByte .a p →
        Scrub.Low.byte (reload service z) p = Scrub.Low.byte (caller b y.m.mem) p := by
  obtain ⟨valid,_,_⟩ := ServicePolicy.admission_iff.mp (ServiceCapstone.accepted ok).1
  have cert := (gate valid).1
  have live : (caller b y.m.mem).m.mem (8*slot true) = token true :=
    live_after_reset (y := y) (live_after_irq ok e init) effect
  have ready : BootSecondEntry.Ready b (caller b y.m.mem).m.mem :=
    ServiceContinuity.after_reset (y := y) (BootSecondEntry.afterA ok e init) effect
  exact successor cert (caller_ready cert) live ready

end FormLang.Architecture.BootScheduleFrame
