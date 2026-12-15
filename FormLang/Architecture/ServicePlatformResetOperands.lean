import FormLang.Architecture.ServicePlatformExitReport

/-! Read operands at the serial return and the following service call. -/
namespace FormLang.Architecture.ServicePlatformResetOperands
open Backend.X64 Backend.X64.Dispatch Backend.X64ShippedAccept BootByteWalk
open BootPair BootInterrupt BootSerialAccess BootExitToReset

variable {x : XSt} {i : Bool} {lsr : Nat → Nat} {B : Nat} {m : Bytes} {t : BootSerialReturn.S} {n : Nat}

theorem hits (a : ServicePlatformExitSample.Sample x i)
    (r : ServicePlatformExitReport.Report lsr B m x t n i) :
    Low.Hit t.x.m (t.x.r RSP + 120) false ∧ Low.Hit t.x.m (t.x.r 3 + 16) false := by
  have s := BootSerialReturn.reported a.incoming r.eff
  have h := operand_hits a.incoming
  rw [s.sp,s.job]
  exact ⟨s.stable.hit (h.2.2 false 120 (by decide)),s.stable.hit (h.2.1 false 16 (by decide))⟩

theorem inputs (a : ServicePlatformExitSample.Sample x i)
    (r : ServicePlatformExitReport.Report lsr B m x t n i) :
    t.x.m.mem (t.x.r RSP + 120) = 129 ∧
    (let u := BootCallSite.call (classify t.x) 0x100307
     Low.Hit u.m (u.r 3 + 24) false ∧ 8 ≤ u.r RSP ∧ u.r RSP < 2^64 ∧
       u.m.mem (u.r 3 + 24) < 2^64) := by
  have s := BootSerialReturn.reported a.incoming r.eff
  constructor
  · rw [s.sp,s.rest _ (.inr (Nat.le_refl _)),← a.incoming.sp,a.vector]
  have c := (classify_return a.incoming a.vector s).2
  obtain ⟨p,hit,_⟩ := footprint a.incoming c
  have wr : Low.Hit (classify t.x).m ((classify t.x).r RSP - 8) true := by
    rw [c.sp,show frame i - 8 = word i 0 + 0 by cases i <;> rfl]
    exact (p.bytes 0 (by decide)).1
  have job := ((BootCallSite.call_step _ service.ra wr).2.1 3 (by decide)).trans c.job
  change let u := BootCallSite.call (classify t.x) service.ra
         Low.Hit u.m (u.r 3 + 24) false ∧ 8 ≤ u.r RSP ∧ u.r RSP < 2^64 ∧
           u.m.mem (u.r 3 + 24) < 2^64
  refine ⟨hit,?_,?_,?_⟩
  · rw [p.sp]; cases i <;> decide
  · rw [p.sp]; cases i <;> decide
  · rw [job,p.store,X86.upd,ite_eq_right (by cases i <;> decide),
      c.rest _ (.inl (by cases i <;> decide)),(BootTraceSample.metadata_eq staged_receipt a.metadata).1]
    cases i <;> decide

#print axioms hits
#print axioms inputs
end FormLang.Architecture.ServicePlatformResetOperands
