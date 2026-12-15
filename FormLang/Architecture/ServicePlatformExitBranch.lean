import FormLang.Architecture.ServicePlatformExitSafe

namespace FormLang.Architecture.ServicePlatformExitBranch
open Backend.X64 BootPair BootInterrupt BootCallSite

private theorem dispatch {y z : XSt} {k : Nat}
    (h : Ready (ServiceDispatch.stage y) false false) (br : ServiceDispatch.Branch false y z k)
    (a : Nat) (high : frame true ≤ a) : (reload service z).m.mem a = y.m.mem a := by
  obtain ⟨args,en,sv,_,mem,read⟩ := prepare h
  have sp := (issued h).2.1
  obtain ⟨w,path,stop,_,_,_,_,cells,hits⟩ := Dispatch.Low.wrapped en _ sv
  obtain ⟨rfl,_⟩ := ret_det stop br.run path
  have sep : BootWrapped.stack false + 8 ≤ frame true ∧ 8*slot false < frame true ∧
      8*result < frame true := by decide
  have safe : Dispatch.Low.Outside (issue service (ServiceDispatch.stage y)) a := by
    rw [Dispatch.Low.Outside,sp]; exact .inr (Nat.le_trans sep.1 high)
  have cur : (issue service (ServiceDispatch.stage y)).r 7 = slot false := args.1
  have dest : (issue service (ServiceDispatch.stage y)).r 1 = result := args.2.2.2
  have ns : a ≠ BootWrapped.stack false := by omega
  have nj : a ≠ 8*slot false := by omega
  have nr : a ≠ 8*result := by omega
  rw [BootScheduleFrame.reload_mem (site := service) (hits _ _ read),cells _ safe,
    Dispatch.Low.writes,cur,dest,mem]
  simp only [X86.upd,ite_eq_right nr,ite_eq_right nj,ite_eq_right ns]; rfl

/-- All 22 words, including the two normalized interrupt slots, survive A's exit. -/
theorem saved {x v irq u y z : XSt} {k : Nat} {m : BootByteWalk.Bytes}
    (s : ServicePlatformExitSafe.Safe x v m) (mem : irq.m.mem = BootByteWalk.word m)
    (inc : BootInterrupt.Incoming irq false) (rd : BootExitToReset.Ready false irq u)
    (eff : Scrub.Low.Result .a u y) (br : ServiceDispatch.Branch false y z k) :
    ∀ j, j < 22 → (BootCallSite.reload BootCallSite.service z).m.mem (BootInterrupt.frame true + 8*j) =
      BootByteWalk.word (ServicePlatformInitBytes.byte v) (BootInterrupt.frame true + 8*j) := by
  intro j hj
  have sep : frame false + 120 ≤ frame true ∧ Scrub.Low.stack .a ≤ frame true ∧
      8*(Scrub.Low.first .a + 1024) ≤ frame true := by decide
  let a := frame true + 8*j
  have high : frame true ≤ a := Nat.le_add_right _ _
  have serial := rd.rest a (.inr (Nat.le_trans sep.1 high))
  have scrub := eff.frame a (.inr (Nat.le_trans sep.2.1 high)) (by intro n hn; omega)
  rw [mem] at serial
  exact (dispatch (ServiceDispatch.ready inc rd eff) br a high).trans
    (scrub.trans (serial.trans (s.saved j hj)))

#print axioms saved
end FormLang.Architecture.ServicePlatformExitBranch
