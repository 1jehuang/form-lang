import FormLang.Architecture.BootScheduleFrame
import FormLang.Backend.X64GuestRetAccess
import FormLang.Backend.X64ShippedPaired

namespace FormLang.Architecture.ServicePlatformSettleDispatchEffect
open Backend.X64 BootCallSite BootPair
open Backend.X64ShippedPaired (staged_paired)

private theorem load_root (a : XSt) : (exec1 (.ld 0 0) a).m.cr3 = a.m.cr3 := by
  simp only [exec1,x86,X86.step]
  split <;> rfl

/-- Terminal dispatch reads the peer word without assuming that it is live. -/
theorem execute {x i} (h : Ready x i false) :
    ∃ z k, XSteps Dispatch.program 0 (issue service x) 24 z k ∧
      k = 7 + Dispatch.ticks (x.m.mem (token (!i))) + 6 ∧
      Guest.RetAccess.destination z = some 0x100326 ∧
      (reload service z).r 0 = x.m.mem (token (!i)) ∧
      nextPC service z = (if x.m.mem (token (!i)) = 0 then service.donePC else service.resumePC) ∧
      (reload service z).m.mem (token i) = 0 ∧ (reload service z).m.cr3 = x.m.cr3 ∧
      ∀ a, (a < BootWrapped.stack i - 48 ∨ BootWrapped.stack i + 8 ≤ a) →
        a ≠ token i → a ≠ 0x101130 → (reload service z).m.mem a = x.m.mem a := by
  obtain ⟨c,site,_,args,z,run,_,ra,_,read,pc,pick⟩ := BootCallSite.execute staged_paired h
  have eq := Option.some.inj (site.symm.trans (linked staged_paired).1)
  subst c
  have addr (j : Bool) : 8*slot j = token j := by cases j <;> decide
  have sel : (Dispatch.Low.view z).mem result = x.m.mem (token (!i)) := by
    rw [pick,addr]; simp [BootDispatch.pick,resume]; exact Eq.symm
  rw [sel] at pc
  obtain ⟨_,en,sv,_,mem,rd⟩ := prepare h
  obtain ⟨_,sp,_,_,call⟩ := issued h
  obtain ⟨w,path,stop,rsp,tr,_,_,cells,stable⟩ := Dispatch.Low.wrapped_stable en _ sv
  obtain ⟨rfl,_⟩ := ret_det stop run path
  let s := issue service x
  have hit : Dispatch.Low.Hit z.m service.reload false := stable.hit rd
  have frame (a : Nat) (out : a < BootWrapped.stack i - 48 ∨ BootWrapped.stack i + 8 ≤ a)
      (nd : a ≠ 8*result) :
      (reload service z).m.mem a = if a = token i then 0 else x.m.mem a := by
    have safe : Dispatch.Low.Outside s a := by rw [Dispatch.Low.Outside,sp]; exact out
    have cur : s.r 7 = slot i := args.1
    have dest : s.r 1 = result := args.2.2.2
    have zero : s.r 2 = 0 := args.2.2.1
    have ns : a ≠ BootWrapped.stack i := by omega
    rw [BootScheduleFrame.reload_mem (site := service) hit,cells _ safe,
      Dispatch.Low.writes,cur,dest,zero,mem,addr]
    simp only [X86.upd,ite_eq_right nd,ite_eq_right ns]
  refine ⟨z,_,run,?_,?_,read.trans sel,pc,?_,?_,?_⟩
  · have ptr : s.r 6 = slot (!i) := args.2.1
    have sep : 8*slot (!i) ≠ BootWrapped.stack i := by cases i <;> decide
    rw [ptr,mem,X86.upd,ite_eq_right sep,addr]
  · rw [Guest.RetAccess.destination,tr,← rsp]
    exact congrArg some ra
  · rw [frame _ (by cases i <;> decide) (by cases i <;> decide),ite_eq_left rfl]
  · exact (load_root ((exec1 .ret z).set 0 service.reload)).trans (stable.cr3.trans call.cr3)
  · intro a out cur nd
    rw [frame a out nd,ite_eq_right cur]

#print axioms execute
end FormLang.Architecture.ServicePlatformSettleDispatchEffect
