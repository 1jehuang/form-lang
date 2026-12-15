import FormLang.Architecture.ServicePlatformExitSample
import FormLang.Architecture.ServicePlatformExitSerial

/-! A single decoded output row from the supplied interrupt. The valid-row
branch is sampled, as in ServiceSerial. The bytes for the serial routine
come from the memory left by delivery, not a second staged execution. -/
namespace FormLang.Architecture.ServicePlatformExitReport
open Backend.X64 Backend.X64ShippedAccept BootByteWalk BootPair BootInterrupt
open BootSerialAccess BootSerialReturn ServicePlatformExitSample

variable {m : Bytes} {x : XSt} {B : Nat} {lsr : Nat → Nat}

def entry (t : S) := BootExitToReset.setup (classify t.x)

def source (x : XSt) := start x (x.m.mem (token false + 24))

structure Report (lsr : Nat → Nat) (B : Nat) (m : Bytes) (x : XSt) (t : S) (n : Nat) : Prop where
  route : Receipt.route (BootTraceSample.sample x outer.ra) Receipt.branches = .valid
  run : BootSerialReturn.Run lsr (ServicePlatformExitSerial.code m) (source x) t n
  bound : n ≤ rowBound B
  pc : t.pc = outer.ra
  eff : Eff false (caller x) t.x
  ports : Uart t
  charge : (classify t.x).r 2 = 0
  ready : BootExitToReset.Ready false x (entry t)
  call : Scrub.Low.Call .a (entry t)
  ptr : (entry t).m.mem (token false + 24) = 8*Sys.KBootQuota.data false

theorem report (a : Sample x) (link : ServicePlatformExitSerial.code m = code staged)
    (w : Within B lsr) : ∃ t n, Report lsr B m x t n := by
  have route := (BootExitToReset.complete a.incoming a.vector staged_receipt a.metadata a.data
    (a.answer outer.ra)).1
  obtain ⟨t,n,run,bound,pc,eff,ports⟩ := trace staged_receipt w a.incoming
    (x.m.mem (token false + 24))
  have rd := ServiceSerial.after_report a.incoming a.vector eff
  have charge := (BootExitToReset.classify_return a.incoming a.vector
    (BootSerialReturn.reported a.incoming eff)).1
  refine ⟨t,n,route,?_,bound,pc,eff,ports,charge,rd,
    rd.call a.incoming staged_receipt a.metadata a.data,?_⟩
  · rw [link]; exact run
  · exact (BootTraceSample.metadata_eq staged_receipt (rd.metadata false a.metadata)).1

#print axioms report
end FormLang.Architecture.ServicePlatformExitReport
