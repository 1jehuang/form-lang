import FormLang.Architecture.BootSecondEntry
import FormLang.Architecture.BootIRQAccess
import FormLang.Backend.X64DispatchAccess
import FormLang.Backend.X64ShimAccess

/-!
# Exit A, scrub A, run B in inherited RAM, scrub B

The paired post-yield projection carries the *whole* physical word map from
A's reset to B's user entry. Cached mappings and registers are constructed
at the call boundaries. Reset preparation marks six table entries, but does
not overwrite either private page pair. This is a warm-path witness, not a
continuous execution of the boot loader, scheduling glue or interrupt code.
-/
namespace FormLang.Architecture.ServiceContinuity
open Backend.X64 Guest ServiceRetirement ServiceCertificate ServiceHandoff
open Sys.KBootPages (privateByte root)
open Scrub.Low (resetCaller resetMemory byte Prepared)

variable {b : Image} {uart : Receipt.Bytes}

abbrev resetAt (b : Image) (i : Bool) (irq : XSt) :=
  resetCaller b (jobId i) (resetMemory irq.m.mem)

/-- All B inputs and protected metadata survive A's actual reset path. -/
theorem after_reset {x y : XSt} (ready : BootSecondEntry.Ready b x.m.mem)
    (effect : Scrub.Low.Result .a (resetAt b false x) y) : BootSecondEntry.Ready b y.m.mem := by
  have high (p) (hp : Placement.dataPA .b ≤ p) : y.m.mem p = x.m.mem p := by
    have bounds : Scrub.Low.stack .a < Placement.dataPA .b ∧
        8*(Scrub.Low.first .a+1024) ≤ Placement.dataPA .b := by decide
    rw [effect.frame p (.inr (by omega)) (by intros; omega)]
    exact Scrub.Low.resetMemory_high _ hp
  apply ready.transport
  · intro j _; exact high _ (Nat.le_add_right _ _)
  · intro d _; exact high _ (Nat.le_trans (by decide : Placement.dataPA .b ≤ BootPair.token true)
      (Nat.le_add_right _ _))

private theorem install_keeps (s : XSt) (t : BootInterrupt.Trap) {a : Nat}
    (ha : privateByte .a a) : (BootInterrupt.install s true t).m.mem a = s.m.mem a := by
  have gap : BootInterrupt.current < (root .a+4)*4096 ∧
      (root .a+6)*4096 < BootInterrupt.frame true := by decide
  unfold privateByte at ha
  simp only [BootInterrupt.install]
  have aux (k : Nat) : a ≠ BootInterrupt.frame true + 120 + k := by omega
  simp only [ite_eq_right (show a ≠ BootInterrupt.current by omega),
    ite_eq_right (show a ≠ BootInterrupt.frame true + 120 by omega),
    ite_eq_right (aux 8), ite_eq_right (aux 16), ite_eq_right (aux 24),
    ite_eq_right (aux 32), ite_eq_right (aux 40), ite_eq_right (aux 48)]

/-- Not just a fresh warm B state: the second call and its actual INT 129
installation preserve every aligned cell in A's previously cleared region. -/
theorem peer_preserved {irq : XSt} (ok : ServiceCapstone.check b = some uart)
    (code : Exit.check b) (e : ExitAt b true irq) (a : Nat) (ha : privateByte .a a) :
    irq.m.mem a = e.x.m.mem a := by
  obtain ⟨valid,shim,_⟩ := ServicePolicy.admission_iff.mp (ServiceCapstone.accepted ok).1
  have cert := (gate valid).1
  obtain ⟨y,z,n,stage,path,_,_,_,_,_,frame,_⟩ :=
    Call.complete (inputs valid _) e.start shim code
  have sy := ServiceHandoff.deterministic stage e.shim
  subst y
  obtain ⟨rfl,_⟩ := ret_det Low.Wrapper.terminal path e.path
  let s := ServiceExitGate.supervisor e.kernel (Exit.publish (exec1 .ret e.z))
  let u := BootTSS.setStack (BootTSS.planned b true) e.user
  have hit := BootIDT.delivers cert .exit s true u e.gf
  rw [BootGate.run_correct cert (show u.cs = 0x23 from e.cs)
    (BootTSS.stack cert (BootTSS.selected cert true) e.user).1] at hit
  have eq := Option.some.inj (e.entered.symm.trans hit)
  refine Eq.trans (b := s.m.mem a) ?_ (frame a ha)
  rw [eq]
  exact install_keeps s _ ha

structure Pair (b : Image) where
  a : XSt
  first : ExitAt b false a
  mid : XSt
  firstReset : XSteps Scrub.reset 0 (resetAt b false a) 28 mid 11283
  bIRQ : XSt
  second : ExitAt b true bIRQ
  inheritRAM : second.x.m.mem = mid.m.mem
  last : XSt
  secondReset : XSteps Scrub.reset 0 (resetAt b true bIRQ) 28 last 11283

/-- Any execution satisfying these segment boundaries clears both jobs,
even though the second guest actually executes between reset calls. -/
theorem cleared (ok : ServiceCapstone.check b = some uart) (code : Exit.check b) (p : Pair b) :
    ∀ t a, privateByte t a → byte p.last a = 0 := by
  have valid := (ServicePolicy.admission_iff.mp (ServiceCapstone.accepted ok).1).1
  have cert := (gate valid).1
  have first := Scrub.Low.reset_prepared cert (inputs valid .a).job p.a.m.mem
  have second := Scrub.Low.reset_prepared cert (inputs valid .b).job p.bIRQ.m.mem
  refine (Scrub.Low.both_cleared cert first p.firstReset ?_ second p.secondReset).2.2
  intro a ha
  have own : privateByte .a (cell a) := by unfold cell privateByte at *; omega
  change Isa.getB (resetMemory p.bIRQ.m.mem (cell a)) _ _ = _
  rw [Scrub.Low.resetMemory_private _ _ _ ha,peer_preserved ok code p.second _ own,p.inheritRAM]
  rfl


/-- Construct both user paths and both resets in dependency order. The
second start is given the complete word map of the first reset, not a copy
of the image. The warm projection does not simulate scheduling code. -/
theorem construct (ok : ServiceCapstone.check b = some uart) (code : Exit.check b)
    (u v : Sys.X86Trap.St) (cu : u.cs = 0x23) (cv : v.cs = 0x23) (gf : Nat → Nat) :
    ∃ p : Pair b, p.first.x = BootExitContext.user b false ∧
      RetAccess.Certified b .a p.first.z ∧ RetAccess.Certified b .b p.second.z ∧
      BootInterrupt.Incoming p.a false ∧ BootInterrupt.Incoming p.bIRQ true ∧
      p.first.n + p.second.n + 2 ≤ 95*((job b .a).code.length + (job b .b).code.length) + 152 := by
  have valid := (ServicePolicy.admission_iff.mp (ServiceCapstone.accepted ok).1).1
  have cert := (gate valid).1
  obtain ⟨a,first,init,retA,inA,_,boundA,_⟩ := warm (i := false) ok code u cu gf
  have pa := Scrub.Low.reset_prepared cert (inputs valid .a).job a.m.mem
  obtain ⟨_,_,mid,xa,frame,_⟩ := Scrub.Low.paired cert pa.layout pa.path pa.cpl pa.warm pa.ptr pa.len pa.sp
  have ready := after_reset (BootSecondEntry.afterA ok first init) frame
  obtain ⟨d,second,ram,retB,inB,_,boundB,_⟩ := BootSecondEntry.warm ok code ready v cv gf
  have pb := Scrub.Low.reset_prepared cert (inputs valid .b).job d.m.mem
  obtain ⟨_,_,last,xb,_⟩ := Scrub.Low.paired cert pb.layout pb.path pb.cpl pb.warm pb.ptr pb.len pb.sp
  refine ⟨⟨a,first,mid,xa,d,second,ram,last,xb⟩,init,retA,retB,inA,inB,?_⟩
  change first.n + second.n + 2 ≤ _
  change first.n + 1 ≤ 95 * (job b .a).code.length + 76 at boundA
  change second.n + 1 ≤ 95 * (job b .b).code.length + 76 at boundB
  omega

private theorem rows (a d : Option UInt8) :
    let fs := [Receipt.exitFrame 0x201000 a, Receipt.exitFrame 0x202000 d]
    (∀ f ∈ fs, ¬BootFaultPolicy.malformed f) ∧
    BootFaultPolicy.reports fs = BootFaultPolicy.ordered a d := by
  intro fs
  have left := exit_observation 0x201000 a
  have right := exit_observation 0x202000 d
  have slot (s : Receipt.Word) (v : Option UInt8) :
      (BootFaultPolicy.report (Receipt.exitFrame s v)).1 = s := by cases v <;> rfl
  constructor
  · simpa only [fs,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
      using And.intro left.2.1 right.2.1
  · have l : BootFaultPolicy.report (Receipt.exitFrame 0x201000 a) = (0x201000,a) :=
      Prod.ext (slot 0x201000 a) left.2.2
    have r : BootFaultPolicy.report (Receipt.exitFrame 0x202000 d) = (0x202000,d) :=
      Prod.ext (slot 0x202000 d) right.2.2
    simp only [BootFaultPolicy.reports,fs,List.filter_cons,decide_eq_false left.1,
      decide_eq_false right.1,Bool.not_false,ite_true,List.filter_nil,List.map_cons,List.map_nil,
      BootFaultPolicy.ordered,l,r]

/-- The two terminal snapshots (sampled before each reset) produce exactly
the checked UART and the final memory has neither job's live private bytes. -/
theorem result (ok : ServiceCapstone.check b = some uart) (code : Exit.check b) (p : Pair b)
    (ra rb : Nat) :
    (Receipt.program b).map (fun program => BootFaultPolicy.run program
      [BootTraceSample.sample p.a ra, BootTraceSample.sample p.bIRQ rb]) = some (uart,.halt 16) ∧
    released b 33 uart = some (answer b .a,some 255) ∧
    ∀ t a, privateByte t a → byte p.last a = 0 := by
  have wire := (ServiceCapstone.accepted ok).1
  obtain ⟨valid,_,eq⟩ := ServicePolicy.admission_iff.mp wire
  refine ⟨?_,(ServiceCapstone.proof ok).2.2.1,cleared ok code p⟩
  rw [(p.first.effect ok code).2 ra,(p.second.effect ok code).2 rb,eq]
  exact (BootFaultPolicy.checked_transcript_iff (gate valid).2 _ _ _).mpr (rows _ _)

end FormLang.Architecture.ServiceContinuity
