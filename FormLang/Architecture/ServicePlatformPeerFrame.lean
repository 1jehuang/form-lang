import FormLang.Architecture.ServicePlatformYield

namespace FormLang.Architecture.ServicePlatformPeerFrame
open Backend.X64 Backend.X64ShippedAccept BootByteWalk ServicePlatformFirstData
open Sys.X86Trap (St)
/-- Only the consumed frame slots must agree across the two restore views. -/
theorem transfer {z y : XSt} {m : Bytes} {scratch u : St} {b : ByteArray}
    (ok : PairedImage.accept b = true)
    (kept : BootRestore.Retained true z (replace y m))
    (boot : BootRestore.execute b (BootRestore.view z true scratch) = some u)
    (init : ServiceStart.Initial true u) :
    ∃ v, BootRestore.executeCode PairedImage.restoreBytes
        (BootRestore.view (replace y m) true scratch) = some v ∧
      ServiceStart.Initial true v ∧
      v = {u with mem := (BootRestore.view (replace y m) true scratch).mem} := by
  have run := BootRestore.transfer ok kept boot
  rw [BootRestore.execute, PairedImage.restore_site ok] at run
  exact ⟨_, run, ⟨init.regs, init.pc, init.cs, init.flags, init.sp, init.ss, init.user⟩, rfl⟩

/-- Delivery uses the observed RSP0 and replaces user memory in BootGate.prior. -/
theorem invoke {code : ByteArray} {z x : XSt} {m : Bytes} {u v : St} {gf} {mem : Nat → Nat}
    (same : v = {u with mem := mem})
    (tss : BootByteWalk.word m 0x1010c4 = 0x117000)
    (h : BootIDT.invoke code 128 true
      (ServiceExitGate.supervisor (BootExitContext.kernel staged true) z) true
      (BootTSS.setStack (BootTSS.planned staged true) (ServiceStart.afterInt u)) gf = some x) :
    BootIDT.invoke code 128 true
      (ServiceExitGate.supervisor (BootExitContext.kernel staged true) z) true
      (ServiceStart.afterInt (ServicePlatformFirstFrame.observed m v)) gf = some x := by
  rw [same, ServicePlatformFirstFrame.observed, BootTSS.fromBytes, show 0x1010c0 + 4 = 0x1010c4 by rfl, tss]
  exact h

/-- The two initial states differ in their register requirements, but the
GDT check and IRET outcome depend only on the return frame. -/
theorem allowed {initial ram m u} (h : ServicePlatform.Handoff initial ram)
    (same : ∀ a, 0x101070 ≤ a →
      (a+8 ≤ 0x1010b0 ∧ (a+8 ≤ 0x10109a ∨ 0x1010a0 ≤ a)) → word m a = word ram a)
    (init : ServiceStart.Initial true u) : ServicePlatformFirstGDT.Allowed m u := by
  let first := {u with gpr := fun r =>
    if r = 12 then Placement.dataVA (ServiceHandoff.jobId false) else 0}
  have start : ServiceStart.Initial false first :=
    ⟨fun _ _ => rfl, init.pc, init.cs, init.flags, init.sp, init.ss, init.user⟩
  have a := ServicePlatformFirstGDT.allowed h same start
  exact ⟨a.gdtr, a.data, a.code, a.check, a.outcome⟩

end FormLang.Architecture.ServicePlatformPeerFrame
