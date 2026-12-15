import FormLang.Architecture.ServicePlatformFirstResume

namespace FormLang.Architecture.ServicePlatformFirstFrame
open Backend.X64 Backend.X64ShippedAccept BootByteWalk ServicePlatformFirstData
open Sys.X86Trap (St)

def observed (m : Bytes) (u : St) := BootTSS.fromBytes m 0x1010c0 u

/-- Only the consumed frame slots must agree across the two restore views. -/
theorem transfer {ram m : Bytes} {z y : XSt} {scratch u : St} {b : ByteArray}
    (ok : PairedImage.accept b = true)
    (prev : ∀ a, (ServiceLoader.state staged ram).m.mem a = BootByteWalk.word ram a)
    (ret : BootRestore.Retained false (ServiceLoader.state staged ram) z)
    (h : Kept m ram)
    (boot : BootRestore.execute b (BootRestore.view z false scratch) = some u)
    (init : ServiceStart.Initial false u) :
    ∃ v, BootRestore.executeCode PairedImage.restoreBytes
        (BootRestore.view (replace y m) false scratch) = some v ∧
      ServiceStart.Initial false v ∧
      v = {u with mem := (BootRestore.view (replace y m) false scratch).mem} := by
  have kept : BootRestore.Retained false z (replace y m) := by
    intro k hk
    exact (h.frame y k hk).trans ((ret k hk).trans (prev _)).symm
  have run := BootRestore.transfer ok kept boot
  rw [BootRestore.execute, PairedImage.restore_site ok] at run
  exact ⟨_, run, ⟨init.regs, init.pc, init.cs, init.flags, init.sp, init.ss, init.user⟩, rfl⟩

/-- Delivery uses the observed RSP0 and replaces user memory in BootGate.prior. -/
theorem invoke {code : ByteArray} {z x : XSt} {m : Bytes} {u v : St} {gf} {mem : Nat → Nat}
    (same : v = {u with mem := mem})
    (tss : BootByteWalk.word m 0x1010c4 = 0x10d000)
    (h : BootIDT.invoke code 128 true
      (ServiceExitGate.supervisor (BootExitContext.kernel staged false) z) false
      (BootTSS.setStack (BootTSS.planned staged false) (ServiceStart.afterInt u)) gf = some x) :
    BootIDT.invoke code 128 true
      (ServiceExitGate.supervisor (BootExitContext.kernel staged false) z) false
      (ServiceStart.afterInt (observed m v)) gf = some x := by
  rw [same, observed, BootTSS.fromBytes, show 0x1010c0 + 4 = 0x1010c4 by rfl, tss]
  exact h

end FormLang.Architecture.ServicePlatformFirstFrame
