import FormLang.Architecture.ServicePlatformSerialFinish
import FormLang.Architecture.ServicePlatformSerialTransfer
import FormLang.Architecture.ServicePlatformSerialPacket

namespace FormLang.Architecture.ServicePlatformSerialCuts
open ServicePlatformDoneStep (Path step)
open ServicePlatformDone (fuel)
open ServicePlatformDoneCuts (unique)

/-- A DONE report controls all cuts, including the projected HLT fallthrough. -/
theorem of_report {B lsr} {p : ServiceRun.Pair Backend.X64ShippedAccept.staged B lsr}
    {j r v u i} (d : ServicePlatformDone.Report p j r v)
    (cut : Path lsr (ServicePlatformDoneLive.start r) u i) :
    (∃ tail, Backend.X64StagedRun.wire = ServicePortLog.writes u.log ++ tail) ∧
    (u.pc ≠ 0x10106a → u.pc ≠ 0x10106b → ServicePlatformTerminalReply.release u = none) := by
  by_cases lt : i < fuel p j
  · exact ⟨(d.before i lt u cut).2, fun _ _ => ServicePlatformTerminalReply.earlier d cut lt⟩
  by_cases eq : i = fuel p j
  · subst i
    obtain rfl := unique cut d.trace
    exact ⟨⟨[], by rw [List.append_nil,d.written]⟩, fun ne => absurd d.pc ne⟩
  obtain ⟨z,next,pc,log,_⟩ := d.fallthrough
  have halt := d.trace.append (.one next)
  by_cases lastStep : i = fuel p j + 1
  · subst i
    obtain rfl := unique cut halt
    exact ⟨⟨[], by rw [List.append_nil,log,d.written]⟩, fun _ ne => absurd pc ne⟩
  obtain ⟨a,left,right⟩ := ServicePlatformDoneCuts.split cut (fuel p j + 1) (by omega)
  have stop : step lsr a = none := by
    rw [unique left halt,step,pc]
    rfl
  rw [show i - (fuel p j + 1) = (i - (fuel p j + 2)) + 1 by omega] at right
  cases right with
  | step hnext _ => rw [stop] at hnext; contradiction

/-- Complete only the unread suffix for the proof. The actual oracle may stall forever. -/
theorem every {initial ram scratch gf lsr s last t f n g l r u i}
    (h : ServicePlatform.Handoff initial ram)
    (ok : ServicePlatformFinalRun.run ram scratch gf lsr s last t f n g l = some r)
    (pre : Path lsr (ServicePlatformDoneLive.start r) u i) :
    ServicePlatformTerminal.Kept ram s last u ∧
    (∃ tail, Backend.X64StagedRun.wire = ServicePortLog.writes u.log ++ tail) ∧
    (u.pc ≠ 0x10106a → u.pc ≠ 0x10106b → ServicePlatformTerminalReply.release u = none) := by
  obtain ⟨good,w,agree⟩ := ServicePlatformSerialExtend.bound lsr u.reads
  obtain ⟨prior,cut⟩ := ServicePlatformSerialTransfer.cut ok pre agree
  obtain ⟨p,x,k,j,st,_,c,_⟩ := ServicePlatformSerialFinish.of_final h ServiceModeSwitch.witness
    ServiceResume.silent w prior
  refine ⟨ServicePlatformTerminal.kept c pre,?_⟩
  obtain ⟨v,d⟩ := ServicePlatformTerminal.finish st c w
  exact of_report d.out cut

#print axioms of_report
#print axioms every
end FormLang.Architecture.ServicePlatformSerialCuts
