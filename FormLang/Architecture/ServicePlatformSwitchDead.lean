import FormLang.Architecture.ServicePlatformFirstResume

namespace FormLang.Architecture.ServicePlatformSwitchDead
open Backend.X64Trap Sys.X86Trap

private def finish (s : St) := term .iretq {s with rsp := s.rsp + 2}

/-- The last pop overwrites RAX. IRET either rejects both states or replaces flags. -/
private theorem prefixDead (rs : List Nat) (s : St) (g : Nat → Nat) (f : Nat)
    (same : ∀ j, j ≠ 0 → g j = s.gpr j) :
    (run ((rs ++ [0]).map Ins.pop) {s with gpr := g, rflags := f}).bind finish =
    (run ((rs ++ [0]).map Ins.pop) s).bind finish := by
  induction rs generalizing s g with
  | nil =>
    have eq : upd g 0 (s.mem s.rsp) = upd s.gpr 0 (s.mem s.rsp) := by
      funext j
      by_cases h : j = 0
      · simp [upd, h]
      · simp [upd, h, same j h]
    simp only [List.nil_append, List.map_cons, List.map_nil, run, step, Option.bind_some, eq]
    rfl
  | cons r rs ih =>
    apply ih {s with gpr := upd s.gpr r (s.mem s.rsp), rsp := s.rsp + 1}
      (upd g r (s.mem s.rsp))
    intro j hj
    simp only [upd, same j hj]

private theorem decodeRestore (s : St) :
    BootRestore.executeCode PairedImage.restoreBytes s =
      (run (pops (bootRegs.map Reg.num)) s).bind finish := by
  have popBytes : (PairedImage.restoreBytes.extract 10 33).data.toList =
      bytes (restore bootRegs) := by decide +kernel
  have retBytes : (PairedImage.restoreBytes.extract 37 39).data.toList = bytes [.iretq] := by decide +kernel
  have popRun : runBytes 15 (bytes (restore bootRegs)) s =
      run (pops (bootRegs.map Reg.num)) s :=
    (bytes_execute (restore bootRegs) s).trans (run_restore bootRegs s)
  have ret (t : St) : runBytes 1 (bytes [.iretq]) t = term .iretq t := by
    simpa [runOps, eval] using bytes_execute [.iretq] t
  simp only [BootRestore.executeCode, popBytes, retBytes, popRun, ret]
  rfl

theorem dead (s : Sys.X86Trap.St) (a f : Nat) :
    BootRestore.executeCode PairedImage.restoreBytes {s with gpr := Sys.X86Trap.upd s.gpr 0 a, rflags := f} =
    BootRestore.executeCode PairedImage.restoreBytes s := by
  rw [decodeRestore, decodeRestore]
  exact prefixDead (bootRegs.tail.map Reg.num).reverse s (upd s.gpr 0 a) f
    (fun j hj => by simp [upd, hj])

end FormLang.Architecture.ServicePlatformSwitchDead
