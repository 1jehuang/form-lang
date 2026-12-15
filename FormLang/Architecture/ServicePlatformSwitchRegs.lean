import FormLang.Architecture.BootRestore

namespace FormLang.Architecture.ServicePlatformSwitchRegs
open Backend.X64 Backend.X64Trap BootInterrupt
open Sys.X86Trap (St run Ins step upd pops)

/-- Keep the slot projection's stack pointer and all non-register fields. -/
def live (x : XSt) (s : St) : St :=
  {s with gpr := fun j => if j < 16 ∧ j ≠ RSP then x.r j else s.gpr j}

private theorem overwrite (rs : List Nat) (s : St) (g : Nat → Nat)
    (agree : ∀ j, j ∉ rs → g j = s.gpr j) :
    run (rs.map Ins.pop) {s with gpr := g} = run (rs.map Ins.pop) s := by
  induction rs generalizing s g with
  | nil =>
    rw [show g = s.gpr from funext fun j => agree j (by simp)]
  | cons a rs ih =>
    simp only [List.map_cons, run, step, Option.bind_some]
    refine ih {s with gpr := upd s.gpr a (s.mem s.rsp), rsp := s.rsp+1}
      (upd g a (s.mem s.rsp)) ?_
    intro j hj
    by_cases h : j = a
    · simp [upd, h]
    · simp [upd, h, agree j (by simp [h, hj])]

/-- The fifteen pops erase the live input before the skip and IRET. -/
theorem dead (x : XSt) (s : St) :
    BootRestore.executeCode PairedImage.restoreBytes (live x s) =
      BootRestore.executeCode PairedImage.restoreBytes s := by
  have decode (t : St) : runBytes 15 (PairedImage.restoreBytes.extract 10 33).data.toList t =
      run (pops regs) t := by
    rw [show (PairedImage.restoreBytes.extract 10 33).data.toList =
      bytes (restore bootRegs) by decide +kernel]
    exact (bytes_execute (restore bootRegs) t).trans (run_restore bootRegs t)
  have same : run (pops regs) (live x s) = run (pops regs) s := by
    refine overwrite regs.reverse s (live x s).gpr ?_
    intro j hj
    refine ite_eq_right fun h => hj (List.mem_reverse.mpr ?_)
    have covered : ∀ k : Fin 16, k.val ≠ RSP → k.val ∈ regs := by decide
    exact covered ⟨j, h.1⟩ h.2
  simp only [BootRestore.executeCode, decode, same]

end FormLang.Architecture.ServicePlatformSwitchRegs
