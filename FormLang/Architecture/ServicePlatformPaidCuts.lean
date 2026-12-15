import FormLang.Architecture.ServicePlatformSerialCuts
import FormLang.Architecture.ServicePlatformPaidTerminal
import FormLang.Architecture.ServicePlatformPaidKeep

namespace FormLang.Architecture.ServicePlatformPaidCuts
open ServicePlatformDoneStep (Path)
open ServicePlatformInitBytes (byte)
open ServicePlatformIntQuota (view)
open Sys.KBootQuota (Held)

/-- Only the proof completes the unread stream. Account safety holds on the actual prefix. -/
theorem every {initial ram scratch gf lsr s last t f n g l r u i}
    (h : ServicePlatform.Handoff initial ram)
    (ok : ServicePlatformPaidRun.run ram scratch gf lsr s last t f n g l = some r)
    (pre : Path lsr (ServicePlatformDoneLive.start r) u i) :
    (ServicePlatformTerminal.Kept ram s last u ∧
      ∀ i, Held (view (byte u.x)) i 1 true ∧ BootQuotaChain.NoReplay (view (byte u.x)) i) ∧
    (∃ tail, Backend.X64StagedRun.wire = ServicePortLog.writes u.log ++ tail) ∧
    (u.pc ≠ 0x10106a → u.pc ≠ 0x10106b → ServicePlatformTerminalReply.release u = none) := by
  obtain ⟨good,w,agree⟩ := ServicePlatformSerialExtend.bound lsr u.reads
  obtain ⟨prior,cut⟩ := ServicePlatformPaidTransfer.cut ok pre agree
  obtain ⟨p,x,k,j,st,_,all⟩ := ServicePlatformPaidTerminal.execute h ServiceModeSwitch.witness
    scratch gf ServiceResume.silent w
  have len : s.length = k + 49 := by
    apply Classical.byContradiction
    intro ne
    rw [ServicePlatformPaidExact.wrong_length h st ne last t f n g l] at prior
    contradiction
  obtain ⟨result,v,c⟩ := all s last t len (fun _ => 0)
  rw [c.exact] at prior
  split at prior
  · obtain rfl := Option.some.inj prior
    exact ⟨ServicePlatformPaidKeep.kept h c pre, ServicePlatformSerialCuts.of_report c.report cut⟩
  · contradiction

#print axioms every
end FormLang.Architecture.ServicePlatformPaidCuts
