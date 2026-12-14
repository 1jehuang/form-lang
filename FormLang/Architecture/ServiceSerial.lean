import FormLang.Architecture.BootSerialReturn
import FormLang.Architecture.ServiceRetirement

/-! Serial return for either guest execution, including a second entry on
post-scrub memory. The valid-row guard is still sampled, not executed. RSI
is instantiated from the installed job's result pointer. -/
namespace FormLang.Architecture.ServiceSerial
open Backend.X64 Backend.X64.Dispatch Guest BootPair BootInterrupt BootWrapped
open ServiceHandoff ServiceCertificate ServiceExitGate ServiceRetirement
open BootSerialAccess BootExitToReset BootSerialReturn
open BootTSS (tenant)

private theorem installed {s : XSt} {i : Bool} {t : Trap} (vec : t.vector = 129)
    (md : BootTraceSample.Metadata s i b') :
    (install s i t).m.mem ((install s i t).r RSP) = 129 ∧
    BootTraceSample.Metadata (install s i t) i b' := by
  have small : current < token i ∧ token i + 32 < BootInterrupt.frame i := by cases i <;> decide
  have keep (a) (below : a < BootInterrupt.frame i) (ne : a ≠ current) :
      (install s i t).m.mem a = s.m.mem a := by
    have lt (n) : a ≠ BootInterrupt.frame i + 120 + n := by omega
    simp only [install,ite_eq_right ne,ite_eq_right (lt 0),ite_eq_right (lt 8),
      ite_eq_right (lt 16),ite_eq_right (lt 24),ite_eq_right (lt 32),ite_eq_right (lt 40),ite_eq_right (lt 48)]
  constructor
  · change (install s i t).m.mem (BootInterrupt.frame i + 120) = _
    simp [install,show BootInterrupt.frame i + 120 ≠ current by omega,vec]
  · unfold BootTraceSample.Metadata
    rw [keep _ (by omega) (by omega),keep _ (by omega) (by omega)]
    exact md

private theorem sup_mem (K v : XSt) : (supervisor K v).m.mem = v.m.mem := rfl
private theorem sup_cr3 (K v : XSt) : (supervisor K v).m.cr3 = K.m.cr3 := rfl

private theorem installed_data {s : XSt} {i : Bool} (t : Trap) (d : DataHits s i) :
    DataHits (install s i t) i := d

private theorem warmed {b i} {K v : XSt} (warm : Context K i) (data : DataHits K i)
    (cr : K.m.cr3 = (BootExitContext.kernel b i).m.cr3)
    (ctx : ContextAt b i (supervisor (BootExitContext.kernel b i) v)) :
    ContextAt b i (supervisor K v) ∧ DataHits (supervisor K v) i := by
  have root := ctx.root
  have other := ctx.other
  have md := ctx.metadata
  unfold BootTraceSample.Metadata at md
  rw [sup_mem,sup_cr3] at root
  rw [sup_mem] at other md
  refine ⟨⟨⟨warm.stackPage,warm.jobs,warm.resultPage⟩,?_,?_,?_⟩,data⟩
  · rw [sup_mem,sup_cr3,root,cr]
  · rw [sup_mem]; exact other
  · unfold BootTraceSample.Metadata; rw [sup_mem]; exact md

private theorem after_report {i x y} (h : Incoming x i) (vec : x.m.mem (x.r RSP) = 129)
    (eff : Eff i (caller x) y) : Ready i x (setup (classify y)) := by
  have r := BootSerialReturn.reported h eff
  have vector : y.m.mem (y.r RSP + 120) = 129 := by
    rw [r.sp,r.rest _ (.inr (Nat.le_refl _)),← h.sp,vec]
  have service : AtService i x (classify y) := by
    unfold classify charge
    rw [vector]
    exact ⟨r.sp,r.job,r.df,
      ⟨r.stable.tlb,r.stable.cr3,r.stable.cpl,r.stable.smap,r.stable.ac,r.stable.pkru⟩,r.rest⟩
  exact (footprint h service).2.2.2.2.2

/-- Keep the supplied path and its exact IRQ through the bounded serial run
and the reset CALL, using the identity-cached supervisor view. -/
theorem complete {b uart i x y z n B lsr} (ok : ServiceCapstone.check b = some uart)
    (exit : Exit.check b) (init : Call.Start b (jobId i) x)
    (shim : Shim.Run (Shim.region b) 0x200002 x 0x200050 y 12)
    (path : XSteps Invoke.program 0 y Low.Wrapper.exitPC z n)
    (ctx : ContextAt b i (supervisor (BootExitContext.kernel b i) (Exit.publish (exec1 .ret z))))
    (u : Sys.X86Trap.St) (cs : u.cs = 0x23) (gf : Nat → Nat) (w : Within B lsr) :
    ∃ irq, ∃ e : ExitAt b i irq, ∃ t m,
      e.x = x ∧ e.z = z ∧ e.n = n ∧ e.kernel = BootExitSetup.warm b i ∧
      e.user = u ∧ e.gf = gf ∧
      Incoming irq i ∧ irq.m.mem (irq.r RSP) = 129 ∧
      BootTraceSample.Metadata irq i b ∧
      Receipt.route (BootTraceSample.sample irq outer.ra) Receipt.branches = .valid ∧
      BootSerialReturn.Run lsr (BootSerialReturn.code b) (start irq (irq.m.mem (token i + 24))) t m ∧
      m ≤ rowBound B ∧ t.pc = outer.ra ∧ Uart t ∧ Eff i (caller irq) t.x ∧
      Ready i irq (setup (classify t.x)) ∧ Scrub.Low.Call (tenant i) (setup (classify t.x)) := by
  obtain ⟨cert,receipt⟩ := gate (ServicePolicy.admission_iff.mp (ServiceCapstone.accepted ok).1).1
  let K := BootExitSetup.warm b i
  let s := supervisor K (Exit.publish (exec1 .ret z))
  obtain ⟨warm,pages⟩ := BootExitSetup.warm_context b i
  obtain ⟨c,data⟩ := warmed warm pages (BootExitSetup.cached_cr3 _) ctx
  obtain ⟨r,irq,sel,hit,incoming,_,sample⟩ := delivered ok exit init shim path K u cs gf c
  have selected := BootTSS.selected cert i
  rw [selected] at sel
  cases sel
  let user := BootTSS.setStack (BootTSS.planned b i) u
  let trap := BootGate.trap .exit user gf
  have run := BootIDT.delivers cert .exit s i user gf
  rw [BootGate.run_correct cert (show user.cs = 0x23 from cs)
    (BootTSS.stack cert selected u).1] at run
  have eq : irq = install s i trap := Option.some.inj (hit.symm.trans run)
  let e : ExitAt b i irq := ⟨x,y,z,n,init,shim,path,K,u,cs,gf,c,hit⟩
  have facts : irq.m.mem (irq.r RSP) = 129 ∧ BootTraceSample.Metadata irq i b := by
    rw [eq]; exact installed (t := trap) rfl c.metadata
  have data' : DataHits irq i := by rw [eq]; exact installed_data trap data
  have valid := (BootExitToReset.complete incoming facts.1 receipt facts.2 data' (sample outer.ra)).1
  obtain ⟨t,m,serial,bound,pc,eff,uartOnly⟩ := BootSerialReturn.trace receipt w incoming
    (irq.m.mem (token i + 24))
  have ready := after_report incoming facts.1 eff
  exact ⟨irq,e,t,m,rfl,rfl,rfl,rfl,rfl,rfl,incoming,facts.1,facts.2,valid,serial,bound,pc,uartOnly,eff,
    ready,ready.call incoming receipt facts.2 data'⟩

end FormLang.Architecture.ServiceSerial
