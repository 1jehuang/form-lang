import FormLang.Architecture.ServicePlatformExitSample
import FormLang.Architecture.ServicePlatformConsole

namespace FormLang.Architecture.ServicePlatformExitCursor
open Backend.X64 Backend.X64ShippedAccept Backend.X64StagedRun Backend.X64StagedPolicy
open BootSerialReturn ServicePlatformQueue ServicePortLog

variable {x : XSt} {B : Nat} {lsr : Nat → Nat} {t : S} {n : Nat}

/-- Read the A row and its LSR cursor directly from the sampled interrupt. -/
theorem row (w : Within B lsr) (a : ServicePlatformExitSample.Sample x)
    (r : BootSerialReturn.Run lsr (code staged) (start x (x.m.mem (BootPair.token false+24))) t n)
    (pc : t.pc = BootSerialAccess.outer.ra) :
    writes t.log = Receipt.line 0x201000 1 42 ∧ cursor lsr B 0 (writes t.log) = some t.reads := by
  have cert := (ServiceCertificate.gate (ServicePolicy.admission_iff.mp
    (ServiceCapstone.accepted admission).1).1).2
  constructor
  · have h := serial cert a.incoming a.metadata r pc
    rw [a.answer,staged_answers.1] at h
    exact h
  · apply read_cursor cert a.incoming a.metadata r pc (fun j => ServiceFinish.poll lsr j B)
    intro j k first
    obtain ⟨d,eq,hit,prior⟩ := first
    obtain ⟨i,small,found⟩ := w j
    have le : d ≤ i := Nat.le_of_not_gt (fun lt => prior i lt found)
    exact ServiceFinish.poll_some_iff.mpr ⟨d,Nat.lt_of_le_of_lt le small,eq,hit,prior⟩

/-- Equal bytes on the same bounded-ready stream determine equal read counts. -/
theorem compare (p : ServiceRun.Pair staged B lsr) (w : Within B lsr)
    (a : ServicePlatformExitSample.Sample x)
    (r : BootSerialReturn.Run lsr (code staged) (start x (x.m.mem (BootPair.token false+24))) t n)
    (pc : t.pc = BootSerialAccess.outer.ra) :
    writes t.log = Receipt.line 0x201000 1 42 ∧ cursor lsr B 0 (writes t.log) = some t.reads ∧
    writes t.log = writes p.a.t.log ∧ t.reads = p.a.t.reads := by
  obtain ⟨bytes,reads⟩ := row w a r pc
  have same : writes t.log = writes p.a.t.log := by
    rw [bytes,lane admission staged_exit]
    change _ = BootFaultPolicy.row (_,ServiceCertificate.answer staged .a)
    rw [staged_answers.1]
    rfl
  refine ⟨bytes,reads,same,?_⟩
  rw [same,ServicePlatformConsole.lane_cursor admission w] at reads
  exact Option.some.inj reads.symm

#print axioms row
#print axioms FormLang.Architecture.ServicePlatformExitCursor.compare
end FormLang.Architecture.ServicePlatformExitCursor
