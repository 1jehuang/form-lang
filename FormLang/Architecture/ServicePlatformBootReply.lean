import FormLang.Architecture.ServicePlatformPaidTerminal
import FormLang.Architecture.ServicePlatformPaidLog

namespace FormLang.Architecture.ServicePlatformBootReply
open BootByteWalk Hardware
open Sys.KBootPages (Tenant)
open Sys.X86Trap (St)
open BootSerialReturn (S)
open ServicePlatformDma (Schedule Batch)
open ServicePlatformPaidTerminal (run recover)

variable {initial ram : Bytes} {scratch : St} {gf lsr : Nat → Nat} {s : Schedule}
  {last : Batch} {t : Tenant} {f n g l i : Nat} {u : S} {rs : List ServiceDma.Reply}

/-- Guest answers and serial accounting for the same successful boot run. -/
theorem reply (h : ServicePlatform.Handoff initial ram)
    (ok : run ram scratch gf lsr s last t f n g l i = some (u,rs)) :
    ServicePlatformRun.Native .a (ServicePlatformRun.payload ram .a) 42 ∧
    ServicePlatformRun.Native .b (ServicePlatformRun.payload ram .b) 255 ∧
    2 * u.x.r 0 + 1 = 33 ∧ ServicePlatformSerialReads.polls u.log = u.reads ∧
    u.log.length = u.reads + 120 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,c,_⟩ := recover h ServiceModeSwitch.witness ServiceResume.silent ok gf
  obtain ⟨a,d,ea,ed,na,nd⟩ := ServicePlatformRun.response h c.report.released
  cases ea
  cases ed
  exact ⟨na,nd,(ServicePlatformRun.release.mp c.report.released).1,ServicePlatformPaidLog.total c⟩

#print axioms reply
end FormLang.Architecture.ServicePlatformBootReply
