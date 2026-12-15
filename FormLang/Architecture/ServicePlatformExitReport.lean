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

def sourceAt (i : Bool) (x : XSt) := start x (x.m.mem (token i + 24))

def source (x : XSt) := sourceAt false x

structure Report (lsr : Nat → Nat) (B : Nat) (m : Bytes) (x : XSt) (t : S) (n : Nat) (i : Bool := false) : Prop where
  route : Receipt.route (BootTraceSample.sample x outer.ra) Receipt.branches = .valid
  run : BootSerialReturn.Run lsr (ServicePlatformExitSerial.code m) (sourceAt i x) t n
  bound : n ≤ rowBound B
  pc : t.pc = outer.ra
  eff : Eff i (caller x) t.x
  ports : Uart t
  charge : (classify t.x).r 2 = 0
  ready : BootExitToReset.Ready i x (entry t)
  call : Scrub.Low.Call (ServiceHandoff.jobId i) (entry t)
  ptr : (entry t).m.mem (token i + 24) = 8*Sys.KBootQuota.data i

theorem report_at (i : Bool) (a : Sample x i) (link : ServicePlatformExitSerial.code m = code staged)
    (w : Within B lsr) : ∃ t n, Report lsr B m x t n i := by
  have route := (BootExitToReset.complete a.incoming a.vector staged_receipt a.metadata a.data
    (a.answer outer.ra)).1
  obtain ⟨t,n,run,bound,pc,eff,ports⟩ := trace staged_receipt w a.incoming
    (x.m.mem (token i + 24))
  have rd := ServiceSerial.after_report a.incoming a.vector eff
  have charge := (BootExitToReset.classify_return a.incoming a.vector
    (BootSerialReturn.reported a.incoming eff)).1
  refine ⟨t,n,route,?_,bound,pc,eff,ports,charge,rd,
    rd.call a.incoming staged_receipt a.metadata a.data,?_⟩
  · rw [link]; exact run
  · exact (BootTraceSample.metadata_eq staged_receipt (rd.metadata i a.metadata)).1.trans
      (by cases i <;> rfl)

theorem report (a : Sample x) (link : ServicePlatformExitSerial.code m = code staged)
    (w : Within B lsr) : ∃ t n, Report lsr B m x t n :=
  report_at false a link w

#print axioms report_at
#print axioms report
end FormLang.Architecture.ServicePlatformExitReport
