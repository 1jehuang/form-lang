import FormLang.Architecture.ServicePlatformPaidTerminal
import FormLang.Architecture.ServicePlatformPaidKeep
import FormLang.Architecture.ServicePlatformDma

namespace FormLang.Architecture.ServicePlatformPaidDma
open Backend.X64 Backend.X64ShippedAccept BootByteWalk Hardware
open Sys.X86Trap (St)
open ServicePlatformRun (Started)
open ServicePlatformInitBytes (byte)
open ServicePlatformDma
open Backend.X64StagedRun Backend.X64StagedPolicy
open ServicePlatformIntQuota (view)
open Sys.KBootQuota (Held)

/-- The busy DMA transcript and readback survive through the terminal OUT
on the same launch, with the ready UART's exact instruction count. -/
theorem witness (initial : Bytes) (scratch : St) (gf : Nat → Nat) :
    let ram := (ServiceDma.run Example.pre (ServiceLoader.load staged initial)).1
    ram 0x800000 = 0 ∧
    ∃ (p : ServiceRun.Pair staged 1 (fun _ => 0x20)) (x : XSt) (k : Nat)
      (r : ServicePlatformFinalRun.End) (u : BootSerialReturn.S),
      Started ram ServiceModeSwitch.exampleInput scratch gf ServiceResume.silent p x k ∧
      ServicePlatformPaid.Complete ram x scratch gf ServiceResume.silent p 119
        (Example.busy (k+48)) Example.last .b gf 13498 13499 r u ∧
      ServicePlatformPaidTerminal.run ram scratch gf (fun _ => 0x20) (Example.busy (k+48))
        Example.last .b 60 13498 62 13499 218 = some (u, Example.transcript (k+48)) ∧
      byte u.x 0x800000 = 0xa5 ∧ u.reads = 119 ∧
      ServiceCertificate.released staged (2 * u.x.r 0 + 1) (ServicePortLog.writes u.log) =
        some (some 42,some 255) ∧
      ∀ i, Held (view (byte u.x)) i 1 true ∧ BootQuotaChain.NoReplay (view (byte u.x)) i := by
  let ram := (ServiceDma.run Example.pre (ServiceLoader.load staged initial)).1
  have h : ServicePlatform.Handoff initial ram := ⟨Example.pre,rfl⟩
  obtain ⟨p,x,k,j,start,io,all⟩ := ServicePlatformPaidTerminal.execute h ServiceModeSwitch.witness
    scratch gf ServiceResume.silent BootSerialReturn.within_ready
  have cursor : j = 119 := Nat.le_antisymm io.reads.2 io.reads.1
  subst j
  obtain ⟨r,u,c⟩ := all (Example.busy (k+48)) Example.last .b (by simp [Example.busy]) gf
  have a := ServicePlatformConsole.lane_cursor admission BootSerialReturn.within_ready p.a
  have b := ServicePlatformConsole.lane_cursor admission BootSerialReturn.within_ready p.d
  rw [ServicePortLog.lane admission staged_exit, show ServiceHandoff.jobId false = .a from rfl,
    staged_answers.1] at a
  rw [ServicePortLog.lane admission staged_exit, show ServiceHandoff.jobId true = .b from rfl,
    staged_answers.2] at b
  have ra : p.a.t.reads = 52 := Nat.le_antisymm (ServicePlatformConsole.bounds a).2
    (ServicePlatformConsole.bounds a).1
  have rb : p.d.t.reads = 52 := Nat.le_antisymm (ServicePlatformConsole.bounds b).2
    (ServicePlatformConsole.bounds b).1
  obtain ⟨pa,pb⟩ := ServicePlatformFinalClock.price p
  rw [pa,pb,ra,rb] at c
  obtain ⟨value,replies⟩ := Example.observed ram (k+48)
  have fuel : ServicePlatformDone.fuel p 119 = 218 :=
    Nat.le_antisymm c.report.bounds.2 c.report.bounds.1
  refine ⟨rfl,p,x,k,r,u,start,c,?_,?_,c.report.reads,c.report.released,
    (ServicePlatformPaidKeep.kept h c c.report.trace).2⟩
  · rw [ServicePlatformPaidTerminal.exact c, fuel, ite_eq_left ⟨rfl,rfl,rfl,rfl,rfl⟩,
      c.replies,replies]
  · exact (c.report.frame.byte_eq _ (by decide)).trans
      ((c.exterior _ (by unfold ServicePlatform.reserved; decide)).trans value)

#print axioms witness
end FormLang.Architecture.ServicePlatformPaidDma
