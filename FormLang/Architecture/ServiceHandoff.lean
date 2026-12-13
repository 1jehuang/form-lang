import FormLang.Architecture.ServiceHistory
import FormLang.Backend.X64GuestCall
import FormLang.Backend.X64QuotaAccess

/-! # User exit to checked SERVICE transcript

The handoff relation supplies machine paths and two memory equalities, never
a predicted status, value or parsing verdict. Entry is after the initial
yield. This slice is uninterrupted until INT 129; it excludes instruction
fetch, construction of the incoming IRQ, and physical UART progress. -/
namespace FormLang.Architecture.ServiceHandoff
open Backend.X64 Guest BootReportHistory BootNativeExecution ServiceCertificate ServicePolicy
open Sys.KBootPages (Tenant)

private theorem deterministic {code pc x q y z n} (r : Shim.Run code pc x q y n)
    (s : Shim.Run code pc x q z n) : y = z := by
  induction r generalizing z with
  | done => cases s; rfl
  | cons f e _ ih =>
    cases s with
    | cons f' e' tail =>
      rw [f] at f'; cases f'
      rw [e] at e'; cases e'
      exact ih tail

abbrev jobId := Sys.KBootQuota.job

structure Published (b : Image) (i : Bool) (irq : XSt) where
  before : XSt
  entry : XSt
  last : XSt
  retired : Nat
  start : Call.Start b (jobId i) before
  shim : Shim.Run (Shim.region b) 0x200002 before 0x200050 entry 12
  path : XSteps Invoke.program 0 entry Low.Wrapper.exitPC last retired
  vector : irq.m.mem (irq.r RSP) = 129
  preserve : ∀ j < 2, irq.m.mem (BootTraceSample.physical i + 8*j) =
    (Exit.publish (exec1 .ret last)).m.mem (Placement.dataPA (jobId i) + 8*j)

/-- Given a post-yield entry and an IRQ that preserves the two physical
words, the publication path exists. No execution witness or result value
is required from the caller. This also covers the constructed warm entry. -/
theorem reaches_exit {b uart} (ok : ServiceCapstone.check b = some uart)
    (exit : Exit.check b) (i : Bool) (x : XSt) (entry : Call.Start b (jobId i) x) :
    ∃ y z n, Shim.Run (Shim.region b) 0x200002 x 0x200050 y 12 ∧
      XSteps Invoke.program 0 y Low.Wrapper.exitPC z n ∧
      n + 1 ≤ 95 * (job b (jobId i)).code.length + 76 ∧
      (∀ a, Sys.KBootPages.privateByte (Sys.KBootPages.peer (jobId i)) a →
        (Exit.publish (exec1 .ret z)).m.mem a = x.m.mem a) ∧
      ∀ irq : XSt, irq.m.mem (irq.r RSP) = 129 →
        (∀ j < 2, irq.m.mem (BootTraceSample.physical i + 8*j) =
          (Exit.publish (exec1 .ret z)).m.mem (Placement.dataPA (jobId i) + 8*j)) →
        Nonempty (Published b i irq) := by
  obtain ⟨valid,shim,_⟩ := admission_iff.mp (ServiceCapstone.accepted ok).1
  obtain ⟨y,z,n,stage,path,_,bound,_,_,_,frame,_⟩ := Call.complete (inputs valid _) entry shim exit
  exact ⟨y,z,n,stage,path,bound,frame,fun _ v p => ⟨⟨x,y,z,n,entry,stage,path,v,p⟩⟩⟩

private theorem canonical_frame {v : XSt} {t : Tenant} {a : Option UInt8}
    (valid : Receipt.canonical (v.m.mem (Placement.dataPA t)) (v.m.mem (Placement.dataPA t + 8)))
    (correct : Call.result t v = a.elim Sys.KService.Response.invalid Sys.KService.Response.result)
    (slot : Receipt.Word) :
    (⟨129,slot,BitVec.ofNat 64 (v.m.mem (Placement.dataPA t)),
      BitVec.ofNat 64 (v.m.mem (Placement.dataPA t + 8))⟩ : Receipt.Frame) = Receipt.exitFrame slot a := by
  rcases valid with ⟨no,z⟩|⟨yes,small⟩
  · cases a <;> simp [Call.result,no,z,Receipt.exitFrame] at correct ⊢
  · cases a with
    | none => simp [Call.result,yes] at correct
    | some byte =>
      simp [Call.result,yes] at correct
      have val := congrArg UInt8.toNat correct
      rw [UInt8.toNat_ofNat',Nat.mod_eq_of_lt small] at val
      rw [yes,val]; rfl

theorem sample_exit {b uart i x} (ok : ServiceCapstone.check b = some uart)
    (exit : Exit.check b) (entry : BootInterrupt.Incoming x i)
    (metadata : BootTraceSample.Metadata x i b) (p : Published b i x) (ra : Nat) :
    BootTraceSample.sample x ra = Receipt.exitFrame (address i) (answer b (jobId i)) ∧
    p.retired + 1 ≤ 95 * (job b (jobId i)).code.length + 76 := by
  obtain ⟨valid,shim,_⟩ := admission_iff.mp (ServiceCapstone.accepted ok).1
  obtain ⟨y,z,n,stage,path,_,bound,canon,correct,_⟩ := Call.complete (inputs valid _) p.start shim exit
  have eq := deterministic stage p.shim
  subst y
  obtain ⟨rfl,rfl⟩ := ret_det Low.Wrapper.terminal path p.path
  refine ⟨?_,bound⟩
  rw [BootTraceSample.agreement entry (gate valid).2 metadata,p.vector,p.preserve 1 (by decide)]
  have zero := p.preserve 0 (by decide)
  simp only [Nat.mul_zero,Nat.add_zero] at zero
  rw [zero]
  exact canonical_frame canon correct _

private theorem exit_observation (slot : Receipt.Word) (a : Option UInt8) :
    ¬BootFaultPolicy.silent (Receipt.exitFrame slot a) ∧
    ¬BootFaultPolicy.malformed (Receipt.exitFrame slot a) ∧
    (BootFaultPolicy.report (Receipt.exitFrame slot a)).2 = a := by
  cases a with
  | none => simp [BootFaultPolicy.silent,BootFaultPolicy.malformed,BootFaultPolicy.report,Receipt.canonical,Receipt.exitFrame]
  | some v =>
    have small : v.toNat < 2^64 := Nat.lt_trans v.toNat_lt (by decide)
    simp [BootFaultPolicy.silent,BootFaultPolicy.malformed,BootFaultPolicy.report,
      Receipt.canonical,Receipt.exitFrame,Nat.mod_eq_of_lt small,v.toNat_lt]

variable {len : Nat} {h : History len}

/-- Successful terminal path. Both sampled results come from the published
words even when there are unrelated silent dispatches between them. -/
theorem reports {b uart} (ok : ServiceCapstone.check b = some uart) (exit : Exit.check b)
    (irq : BootIRQBudget.Trace h) (ra : Nat → Nat)
    (metadata : ∀ j, j < len → BootTraceSample.Metadata (irq.irq j) (h.caller j) b)
    {j k : Nat} (lt : j < k) (last : k < len)
    (firstJob : h.caller j = false) (secondJob : h.caller k = true)
    (a : Published b (h.caller j) (irq.irq j)) (d : Published b (h.caller k) (irq.irq k)) :
    let s := ServiceHistory.actual ok irq ra metadata
    h.Finished ∧ (Receipt.program b).map (fun p => BootFaultPolicy.run p s.frames) = some (uart,.halt 16) := by
  intro s
  have first := Nat.lt_trans lt last
  have off (i) (hi : i < len) (p : Published b (h.caller i) (irq.irq i)) : h.keep i = false := by
    rw [irq.decision i hi]; simp [BootInterrupt.decision,p.vector,BootInterrupt.keep]
  have pair := stops_eq lt last (off j first a) (off k last d)
  refine ⟨finished_iff.mpr ⟨j,k,pair⟩, (ServiceHistory.accepts ok s).mpr ?_⟩
  have event (i) (hi : i < len) (p : Published b (h.caller i) (irq.irq i)) :
      s.terminal i ∧ s.value i = answer b (jobId (h.caller i)) := by
    have eq : s.frame i = Receipt.exitFrame (address (h.caller i)) (answer b (jobId (h.caller i))) :=
      (sample_exit ok exit (irq.incoming i hi) (metadata i hi) p (ra i)).1
    unfold Samples.terminal Samples.value
    rw [eq]
    exact ⟨⟨(exit_observation _ _).1,(exit_observation _ _).2.1⟩,(exit_observation _ _).2.2⟩
  obtain ⟨ta,va⟩ := event j first a
  obtain ⟨td,vd⟩ := event k last d
  rw [firstJob] at va; rw [secondJob] at vd
  have probe := ServiceCapstone.accepted ok
  exact ⟨j,k,pair,firstJob,ta,td,va,vd.trans (peer_reply (admission_iff.mp probe.1).1 probe.2.1)⟩

end FormLang.Architecture.ServiceHandoff
