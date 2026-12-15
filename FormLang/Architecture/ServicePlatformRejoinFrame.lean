import FormLang.Architecture.ServicePlatformBackAgreement

namespace FormLang.Architecture.ServicePlatformRejoinFrame
open Backend.X64 Guest BootInterrupt BootPair ServiceStart

/-- The delayed restore of A returns just past INT, with all other initial
user fields intact. The planned stack top does not read image `b`. -/
theorem resumed {b code : ByteArray} {s irq y z target : XSt}
    {u scratch r : Sys.X86Trap.St} {gf retire}
    (cert : PairedImage.accept code = true) (h : ServiceStart.Initial false u)
    (first : ServiceLoaderTrace.Yield b false s u gf retire irq y z code)
    (held : BootRestore.Retained false (BootCallSite.reload BootCallSite.service z) target)
    (done : BootRestore.execute code (BootRestore.view target false scratch) = some r) :
    r.rip = 0x200002 ∧ ServiceStart.Initial false {r with rip := 0x200000} := by
  let k := ServiceExitGate.supervisor (BootExitContext.kernel b false) s
  let a := BootTSS.setStack (BootTSS.planned code false) (afterInt u)
  have stack : BootTSS.setStack (BootTSS.planned b false) (afterInt u) = a := by
    simp only [a, BootTSS.setStack, BootTSS.planned]
  have invoke := first.invoke
  rw [stack] at invoke
  have path := (BootIDT.delivers cert .yield k false a gf).trans
    (BootGate.run_correct (u := a) cert h.cs (BootTSS.stack cert (BootTSS.selected cert false) (afterInt u)).1 k .yield gf)
  have eq : irq = install k false (BootGate.trap .yield (afterInt u) gf) :=
    Option.some.inj (invoke.symm.trans path)
  have fields : irq.m.mem (irq.r RSP+16) = 0x200002 ∧ irq.m.mem (irq.r RSP+32) = 0x202 ∧
      irq.m.mem (irq.r RSP+40) = 0x205000 ∧ irq.m.mem (irq.r RSP+48) = 0x1b := by
    have low : current < frame false := by decide
    rw [eq]
    simp [install,BootGate.trap,afterInt,XSt.r,X86.upd,h.pc,h.flags,h.sp,h.ss] <;> omega
  obtain ⟨ip,fl,sp,ss⟩ := fields
  have hold : BootRestore.Retained false (save irq) target :=
    fun j hj => (held j hj).trans (first.own j hj)
  obtain ⟨v,run,gr,rip,cs,f,t,q,user⟩ := BootRestore.delayed cert (save_correct first.entry)
    hold scratch (by rw [ip]; exact Or.inl (by decide)) first.entry.cs (by rw [sp])
  have same := Option.some.inj (run.symm.trans done)
  subst v
  refine ⟨rip.trans ip,?_,rfl,cs,f.trans fl,t.trans sp,q.trans ss,user⟩
  intro j hj
  have ne : j ≠ RSP := (by decide : ∀ n ∈ regs, n ≠ RSP) j hj
  have reg : irq.r j = u.gpr j := by rw [eq]; exact ite_eq_right ne
  exact (gr j hj).trans (reg.trans (h.regs j hj))

end FormLang.Architecture.ServicePlatformRejoinFrame
