import FormLang.Architecture.ServicePlatformExitSample
import FormLang.Architecture.ServicePlatformConsole

namespace FormLang.Architecture.ServicePlatformExitCursor
open Backend.X64 Backend.X64ShippedAccept Backend.X64StagedRun Backend.X64StagedPolicy
open BootSerialReturn ServicePlatformQueue ServicePortLog

variable {x : XSt} {B : Nat} {lsr : Nat → Nat} {t : S} {n : Nat}

theorem row_at (i : Bool) (w : Within B lsr) (a : ServicePlatformExitSample.Sample x i)
    (r : BootSerialReturn.Run lsr (code staged) (start x (x.m.mem (BootPair.token i+24))) t n)
    (pc : t.pc = BootSerialAccess.outer.ra) :
    writes t.log = BootFaultPolicy.row (BootReportHistory.address i,
      ServiceCertificate.answer staged (ServiceHandoff.jobId i)) ∧
    cursor lsr B 0 (writes t.log) = some t.reads := by
  have cert := (ServiceCertificate.gate (ServicePolicy.admission_iff.mp
    (ServiceCapstone.accepted admission).1).1).2
  constructor
  · have h := serial cert a.incoming a.metadata r pc
    rw [a.answer] at h
    dsimp only at h
    rw [h]
    cases ServiceCertificate.answer staged (ServiceHandoff.jobId i) with
    | none => rfl
    | some v =>
      have lt : v.toNat < 2^64 := Nat.lt_trans v.toNat_lt (by decide)
      simp [Receipt.exitFrame,BootFaultPolicy.row,Nat.mod_eq_of_lt lt]
  · apply read_cursor cert a.incoming a.metadata r pc (fun j => ServiceFinish.poll lsr j B)
    intro j k first
    obtain ⟨d,eq,hit,prior⟩ := first
    obtain ⟨i,small,found⟩ := w j
    have le : d ≤ i := Nat.le_of_not_gt (fun lt => prior i lt found)
    exact ServiceFinish.poll_some_iff.mpr ⟨d,Nat.lt_of_le_of_lt le small,eq,hit,prior⟩

/-- Read the A row and its LSR cursor directly from the sampled interrupt. -/
theorem row (w : Within B lsr) (a : ServicePlatformExitSample.Sample x)
    (r : BootSerialReturn.Run lsr (code staged) (start x (x.m.mem (BootPair.token false+24))) t n)
    (pc : t.pc = BootSerialAccess.outer.ra) :
    writes t.log = Receipt.line 0x201000 1 42 ∧ cursor lsr B 0 (writes t.log) = some t.reads := by
  obtain ⟨bytes,reads⟩ := row_at false w a r pc
  change _ = BootFaultPolicy.row (_,ServiceCertificate.answer staged .a) at bytes
  rw [staged_answers.1] at bytes
  exact ⟨bytes,reads⟩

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

/-- Compare B on the remainder of the stream after A’s reads. -/
theorem compareB (p : ServiceRun.Pair staged B lsr) (w : Within B lsr)
    (a : ServicePlatformExitSample.Sample x true)
    (r : BootSerialReturn.Run (fun j => lsr (p.a.t.reads+j)) (code staged) (start x (x.m.mem (BootPair.token true+24))) t n)
    (pc : t.pc = BootSerialAccess.outer.ra) :
    writes t.log = Receipt.line 0x202000 1 255 ∧ cursor (fun j => lsr (p.a.t.reads+j)) B 0 (writes t.log) = some t.reads ∧
    writes t.log = writes p.d.t.log ∧ t.reads = p.d.t.reads := by
  have shifted : Within B (fun j => lsr (p.a.t.reads+j)) := by
    intro j
    simpa only [Nat.add_assoc] using w (p.a.t.reads+j)
  obtain ⟨bytes,reads⟩ := row_at true shifted a r pc
  have same : writes t.log = writes p.d.t.log := by
    exact bytes.trans (lane admission staged_exit p.d).symm
  change _ = BootFaultPolicy.row (_,ServiceCertificate.answer staged .b) at bytes
  rw [staged_answers.2] at bytes
  refine ⟨bytes,reads,same,?_⟩
  rw [same,ServicePlatformConsole.lane_cursor admission shifted p.d] at reads
  exact Option.some.inj reads.symm

#print axioms row_at
#print axioms compareB
#print axioms row
#print axioms FormLang.Architecture.ServicePlatformExitCursor.compare
end FormLang.Architecture.ServicePlatformExitCursor
