import FormLang.Architecture.ServicePlatformVoluntaryContext
import FormLang.Architecture.ServicePlatformVoluntaryBytes

namespace FormLang.Architecture.ServicePlatformVoluntaryReady
open ServicePlatformVoluntaryInput (cpu incoming)
open ServicePlatformVoluntaryRegs (exit regs)
open BootPair (token)

private theorem memory {x i} (h : BootInterrupt.Incoming x i) :
    (exit x).m.mem = (ServicePlatformFrontFields.cpu x).m.mem := by
  have r := (ServicePlatformVoluntaryTrace.ret h).2.2.1
  unfold exit ServicePlatformVoluntaryRegs.after
  generalize Backend.X64.exec1 .ret (ServicePlatformVoluntaryTrace.ready x) = y at r ⊢
  exact r

private theorem tokenAligned (i : Bool) : token (!i) % 8 = 0 := by cases i <;> decide

private theorem transfer {a b i} (ctx : BootInterrupt.Context a i) (r : BootCallSite.Ready b i true)
    (reg : a.m.reg = b.m.reg) (df : a.df = b.df) : BootCallSite.Ready a i true :=
  ⟨(congrFun reg 7).trans r.current, (congrFun reg 6).trans r.peer,
    (congrFun reg 2).trans r.tokenArg, (congrFun reg _).trans r.sp,
    df.trans r.df, ctx.stackPage, ctx.jobs i true, ctx.jobs (!i) false, ctx.resultPage⟩

/-- The uninterrupted path retains its own translations up to the dispatcher CALL.
Only aligned memory reads are compared with the projected argument state. -/
theorem ready {o e i c} (s : ServicePlatformYieldState.State o e i)
    (h : ServicePlatformYieldCall.Called o e c i) :
    let a := exit (cpu i o e)
    BootCallSite.Ready a i true ∧ a.m.reg = c.args.m.reg ∧ a.m.cr3 = c.args.m.cr3 ∧
    (∀ p, p%8 = 0 → a.m.mem p = c.args.m.mem p) ∧
    a.m.mem (token (!i)) = token (!i) ∧ ServicePlatformYieldText.Text (ServicePlatformInitBytes.byte a) := by
  let a := exit (cpu i o e)
  obtain ⟨ctx, root⟩ := ServicePlatformVoluntaryContext.context (incoming s)
  have reg : a.m.reg = c.args.m.reg :=
    (regs s).1.trans (congrArg (fun t : Backend.X64.XSt => t.m.reg) h.projected.symm)
  have df : a.df = c.args.df :=
    (regs s).2.1.trans (congrArg (fun t : Backend.X64.XSt => t.df) h.projected.symm)
  have mem : a.m.mem = (ServicePlatformFrontFields.cpu (cpu i o e)).m.mem :=
    memory (incoming s)
  have aligned : ∀ p, p%8 = 0 → a.m.mem p = c.args.m.mem p := by
    intro p hp
    refine (congrFun mem p).trans (Eq.trans ?_ (congrFun h.saved.symm p))
    exact ServicePlatformVoluntaryBytes.aligned s p hp
  refine ⟨transfer ctx h.ready reg df,
    reg, ?_, aligned, (aligned (token (!i)) (tokenAligned i)).trans h.peer, ?_⟩
  · rw [h.projected]
    exact root
  · have bytes : ServicePlatformInitBytes.byte a = ServicePlatformInitBytes.byte
        (ServicePlatformFrontFields.cpu (cpu i o e)) := by
      funext v
      unfold ServicePlatformInitBytes.byte
      rw [mem]
    exact (bytes.trans (ServicePlatformVoluntaryBytes.bytes s)).symm ▸
      (ServicePlatformYieldTrace.stable_at s.live 0x100295).text

#print axioms ready
end FormLang.Architecture.ServicePlatformVoluntaryReady
