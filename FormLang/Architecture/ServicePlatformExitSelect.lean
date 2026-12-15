import FormLang.Architecture.ServicePlatformExitBranch

namespace FormLang.Architecture.ServicePlatformExitSelect
open Backend.X64 BootPair BootCallSite

private theorem load_root (a : XSt) : (exec1 (.ld 0 0) a).m.cr3 = a.m.cr3 := by
  simp only [exec1,x86,X86.step]
  split <;> rfl

private theorem dispatch {i : Bool} {y z : XSt} {k : Nat}
    (h : BootCallSite.Ready (ServiceDispatch.stage y) i false)
    (br : ServiceDispatch.Branch i y z k) :
    k = 7 + Dispatch.ticks (y.m.mem (8*slot (!i))) + 6 ∧ z.m.mem (z.r RSP) = 0x100326 ∧
    (BootCallSite.reload BootCallSite.service z).m.cr3 = y.m.cr3 ∧
    ∀ a, (a < BootWrapped.stack i - 48 ∨ BootWrapped.stack i + 8 ≤ a) → a ≠ 8*slot i → a ≠ 0x101130 →
      (BootCallSite.reload BootCallSite.service z).m.mem a = y.m.mem a := by
  obtain ⟨args,en,sv,ra,mem,read⟩ := prepare h
  obtain ⟨_,sp,_,_,call⟩ := issued h
  have path := br.run
  let s := issue service (ServiceDispatch.stage y)
  obtain ⟨w,run,stop,_,_,slotRA,_,cells,stable⟩ := Dispatch.Low.wrapped_stable en _ sv
  obtain ⟨rfl,len⟩ := ret_det stop path run
  have dest : s.r 1 = result := args.2.2.2
  have hit : Dispatch.Low.Hit z.m service.reload false := stable.hit read
  refine ⟨?_,slotRA.trans ra,?_,?_⟩
  · have ptr : s.r 6 = slot (!i) := args.2.1
    have sep : 8*slot (!i) ≠ BootWrapped.stack i := by cases i <;> decide
    rw [len,ptr,mem,X86.upd,ite_eq_right sep]
    rfl
  · exact (load_root ((exec1 .ret z).set 0 service.reload)).trans (stable.cr3.trans call.cr3)
  · intro a outside cur out
    have safe : Dispatch.Low.Outside s a := by rw [Dispatch.Low.Outside,sp]; exact outside
    have ns : a ≠ BootWrapped.stack i := by omega
    have nj : a ≠ 8*slot i := cur
    have nr : a ≠ 8*result := out
    have src : s.r 7 = slot i := args.1
    rw [BootScheduleFrame.reload_mem (site := service) hit,cells _ safe,Dispatch.Low.writes,src,dest,mem]
    simp only [X86.upd,ite_eq_right nr,ite_eq_right nj,ite_eq_right ns]; rfl

/-- The actual exit branch selects the live peer before switching roots. -/
theorem terminal {y z : XSt} {k : Nat}
    (h : BootCallSite.Ready (ServiceDispatch.stage y) false false)
    (br : ServiceDispatch.Branch false y z k) (live : y.m.mem 0x113000 = 0x113000) :
    k = 22 ∧ z.m.mem (z.r RSP) = 0x100326 ∧
    (BootCallSite.reload BootCallSite.service z).m.cr3 = y.m.cr3 ∧
    ∀ a, (a < 0x10cf18 ∨ 0x10cf50 ≤ a) → a ≠ 0x109000 → a ≠ 0x101130 →
      (BootCallSite.reload BootCallSite.service z).m.mem a = y.m.mem a := by
  obtain ⟨len,post⟩ := dispatch h br
  change k = 7 + Dispatch.ticks (y.m.mem 0x113000) + 6 at len
  rw [live] at len
  exact ⟨len,post⟩

/-- The final exit finds no live peer and retains the current root. -/
theorem halted {y z : XSt} {k : Nat}
    (h : BootCallSite.Ready (ServiceDispatch.stage y) true false)
    (br : ServiceDispatch.Branch true y z k) (dead : y.m.mem 0x109000 = 0) :
    k = 21 ∧ z.m.mem (z.r RSP) = 0x100326 ∧
    (BootCallSite.reload BootCallSite.service z).m.cr3 = y.m.cr3 ∧
    ∀ a, (a < 0x116f18 ∨ 0x116f50 ≤ a) → a ≠ 0x113000 → a ≠ 0x101130 →
      (BootCallSite.reload BootCallSite.service z).m.mem a = y.m.mem a := by
  obtain ⟨len,post⟩ := dispatch h br
  change k = 7 + Dispatch.ticks (y.m.mem 0x109000) + 6 at len
  rw [dead] at len
  exact ⟨len,post⟩

#print axioms halted
#print axioms terminal
end FormLang.Architecture.ServicePlatformExitSelect
