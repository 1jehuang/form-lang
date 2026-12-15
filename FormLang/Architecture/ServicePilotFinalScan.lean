import FormLang.Architecture.ServicePilotLiveDecode
import FormLang.Architecture.ServicePilotStart
import FormLang.Architecture.ServicePilotWitnessElf

/-! Terminal projection on the embedded pilot. The input is an arbitrary live
`XSt`, not a fresh load. Treat the observed boot, count and serial results as
inputs. Assume intact control flow, completing port operations and successful
forward string operations on uninterrupted, identity-mapped ordinary RAM.
The model projects the wipe to whole cells and the scans to their byte tests.
Only the register tail uses `XInstr` execution. This is not a proof of the
firmware, C, all faults, individual wipe stores or delivery of debug exit. -/
namespace FormLang.Architecture.ServicePilotFinalScan
open Backend.X64
open BootByteWalk (Bytes)
open ServicePilotLiveDecode (bytes)
open ServicePilotWitnessElf (pilot pilotView)
open ServicePilotWipe (exitOps)
open Sys.KBootPages (le)

-- Compare the lists directly rather than repeatedly indexing arrays.
private theorem checked_slice (a e : Nat) (template : ByteArray)
    (h : Backend.X64ShippedAccept.sliceG pilotView.tree.get? a (e-a) == template.data.toList) :
    (pilot.extract a e == template) = true := by
  rw [pilotView.extract, beq_iff_eq.mp h]
  simp

theorem checks : ServicePilotStart.check pilot ∧ ServicePilotConsole.check pilot ∧
    ServicePilotWipe.check pilot := by
  simp only [ServicePilotStart.check, ServicePilotConsole.check, ServicePilotWipe.check,
    ServicePilotWipe.code, Bool.and_eq_true]
  repeat' apply And.intro
  all_goals apply checked_slice; decide +kernel

/-- Evaluate every byte of a scan, with both operands from the SCASQ setup. -/
private def scanSpan (b : ByteArray) (i : Nat) (m : Bytes) : Bool :=
  let c := ServicePilotWipe.code b
  let base := le c (i+1) 4
  (List.range (8 * le c (i+6) 4)).all fun j => m (base+j) == 0

private theorem scanSpan_iff (b : ByteArray) (i : Nat) (m : Bytes) :
    scanSpan b i m ↔ ∀ a, ServicePilotWipe.span b i a → m a = 0 := by
  simp only [scanSpan, List.all_eq_true, List.mem_range, beq_iff_eq,
    ServicePilotWipe.span, decide_eq_true_eq]
  let p := le (ServicePilotWipe.code b) (i+1) 4
  constructor
  · intro h a ha
    have eq : p + (a-p) = a := Nat.add_sub_of_le ha.1
    exact (congrArg m eq).symm.trans (h (a-p) (by unfold p; omega))
  · intro h j hj
    exact h _ (by omega)

def scan (m : Bytes) := scanSpan pilot 30 m && scanSpan pilot 45 m

theorem scan_iff (m : Bytes) : scan m ↔ ServicePilotWipe.Verified pilot m := by
  simp only [scan, Bool.and_eq_true, scanSpan_iff, ServicePilotWipe.Verified, Bool.or_eq_true]
  exact ⟨fun h a ha => ha.elim (h.1 a) (h.2 a),
    fun h => ⟨fun a ha => h a (.inl ha), fun a ha => h a (.inr ha)⟩⟩

def Inside (a : Nat) : Prop :=
  (0x107000 ≤ a ∧ a < 0x10d000) ∨ (0x111000 ≤ a ∧ a < 0x11c600)

instance (a : Nat) : Decidable (Inside a) := by unfold Inside; infer_instance

/-- Whole-cell effect of the projected forward stores. -/
def scrub (x : XSt) : XSt :=
  { x with df := false, m := { x.m with mem := fun p => if Inside p then 0 else x.m.mem p } }

/-- Both intervals are cell-aligned, so the live little-endian projection
agrees at every byte with the wipe specified by the encoded operands. -/
theorem scrub_bytes (x : XSt) : bytes (scrub x) = ServicePilotWipe.wipe pilot (bytes x) := by
  funext a
  rw [ServicePilotWipe.exact checks.2.2]
  have same : Inside (cell a) ↔ Inside a := by unfold cell Inside; omega
  change UInt8.ofNat (Isa.getB (if Inside (cell a) then 0 else x.m.mem (cell a)) (a%8) 1) =
    if Inside a then 0 else bytes x a
  by_cases h : Inside a
  · rw [ite_eq_left h, ite_eq_left (same.mpr h)]
    simp [Isa.getB]
  · rw [ite_eq_right h, ite_eq_right (mt same.mp h)]; rfl

theorem scan_scrub (x : XSt) : scan (bytes (scrub x)) := by
  rw [scan_iff, scrub_bytes]
  exact ServicePilotWipe.verified checks.2.2 _

theorem refuse {m : Bytes} {a : Nat} (inside : Inside a) (dirty : m a ≠ 0) :
    scan m = false := by
  apply Bool.eq_false_iff.mpr
  exact fun pass => ServicePilotWipe.refuse checks.2.2 inside dirty ((scan_iff m).mp pass)

/-- The success route skips the pre-diagnostic scan. Either route checks
the final memory. Separating observations also models a failed wipe. -/
def observe (success : Bool) (first last : Bytes) (ready : Nat → Bool) : Nat × Nat :=
  ServicePilotConsole.result pilot success (success || scan first) (scan last) ready

theorem dirty_first {first : Bytes} {a : Nat} (inside : Inside a) (dirty : first a ≠ 0)
    (last : Bytes) (ready : Nat → Bool) : observe false first last ready = (0,18) := by
  rw [observe, refuse inside dirty, ServicePilotConsole.result]
  exact congrArg (fun n => (0,n)) (ServicePilotWipe.linked checks.2.2).2.2.2.2

private theorem bad_result {b : ByteArray} (ok : ServicePilotWipe.check b)
    (s f : Bool) (ready : Nat → Bool) :
    (ServicePilotConsole.result b s f false ready).2 = 18 := by
  cases s <;> cases f <;> exact (ServicePilotWipe.linked ok).2.2.2.2

theorem dirty_last {last : Bytes} {a : Nat} (inside : Inside a) (dirty : last a ≠ 0)
    (success : Bool) (first : Bytes) (ready : Nat → Bool) :
    (observe success first last ready).2 = 18 := by
  simp only [observe, refuse inside dirty, bad_result checks.2.2]

def successRoute (boot calls serial : Nat) : Bool :=
  decide ((ServicePilotStart.route pilot boot calls serial).2 = 0x1005f9)

/-- On failure, wipe and scan before giving the console a fresh stack. -/
def before (x : XSt) (success : Bool) : XSt := if success then x else scrub x

theorem first_ok (x : XSt) (s : Bool) : (s || scan (bytes (before x s))) = true := by
  cases s <;> simp only [before, Bool.false_eq_true, ↓reduceIte, Bool.false_or, Bool.true_or,
    scan_scrub]

private theorem clean_report (s : Bool) (ready : Nat → Bool) :
    let sent := ServicePilotConsole.send ready (ServicePilotConsole.limit pilot) 0
      (ServicePilotConsole.count pilot s)
    ServicePilotConsole.result pilot s true true ready =
      (sent.1, if s && sent.2 then 16 else 17) := by
  have console := checks.2.1
  simp only [ServicePilotConsole.check, Bool.and_eq_true, beq_iff_eq] at console
  have code := beq_iff_eq.mp (Bool.and_eq_true_iff.mp checks.2.2).2
  have good : le ServicePilotConsole.header 34 4 = 16 := by decide +kernel
  have timeout : le ServicePilotConsole.writer 35 4 = 17 := by decide +kernel
  have failed : le ServicePilotWipe.bytes 75 4 = 17 := by decide +kernel
  simp only [ServicePilotConsole.result, console.1.1, console.1.2, code, good, timeout,
    failed, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  generalize (ServicePilotConsole.send _ _ _ _).2 = sent
  cases s <;> cases sent <;> rfl

private theorem budget : ServicePilotConsole.limit pilot = 1000000 ∧
    ServicePilotConsole.count pilot true = 32 := by
  have console := checks.2.1
  simp only [ServicePilotConsole.check, Bool.and_eq_true, beq_iff_eq] at console
  simp only [ServicePilotConsole.limit, ServicePilotConsole.count, console.1.1, console.1.2,
    ByteArray.size_extract, ServicePilotWitnessElf.pilot_size]
  decide +kernel

structure Output where
  last : XSt
  reads : Nat
  status : Nat
  out : XSt

/-- Permit the diagnostic calls to dirty the stack again. `last` is the
state after the common final wipe, just before selecting the exit status.
The first scan cannot fail here (`first_ok`), unlike in `dirty_first`. -/
def runWith (diagnostics : XSt → XSt) (x : XSt) (boot calls serial : Nat)
    (ready : Nat → Bool) : Output :=
  let s := successRoute boot calls serial
  let y := before x s
  let z := scrub (diagnostics y)
  let r := observe s (bytes y) (bytes z) ready
  ⟨z, r.1, r.2, execL exitOps (z.set 3 r.2)⟩

/-- Pure console projection, ignoring the diagnostic scratch writes. -/
def run := runWith id

structure Post (x : XSt) (boot calls serial : Nat) (ready : Nat → Bool) (o : Output) : Prop where
  route : ServicePilotStart.route pilot boot calls serial =
    (decide (boot = 1 ∧ calls = 4),
      if boot = 1 ∧ calls = 4 ∧ serial = 1 then 0x1005f9 else 0x100629)
  earlyScan : let s := successRoute boot calls serial
              (s || scan (bytes (before x s))) = true
  finalScan : scan (bytes o.out)
  cleared : ∀ a, Inside a → bytes o.out a = 0
  outside : ∀ a, ¬Inside a → bytes o.out a = bytes x a
  observed : let s := successRoute boot calls serial
             (o.reads, o.status) = observe s (bytes (before x s)) (bytes o.out) ready
  bounded : o.reads ≤ if successRoute boot calls serial then 32000000 else 15000000
  publicStatus : o.status = 16 ∨ o.status = 17
  success : o.status = 16 ↔ (boot = 1 ∧ calls = 4 ∧ serial = 1) ∧
    (ServicePilotConsole.send ready 1000000 0 32).2
  encoded : encodeAll exitOps = .ok ((pilot.extract 0x18059 0x18090).extract 0 49)
  steps : XSteps exitOps 0 (o.last.set 3 o.status) 16 o.out 16
  memory : o.out.m.mem = o.last.m.mem
  registers : ∀ q, q < 16 → o.out.r q =
    if q = 0 then o.status else if q = 4 then 0x11b020 else 0

private theorem scrub_at (x : XSt) (a : Nat) :
    bytes (scrub x) a = if Inside a then 0 else bytes x a := by
  rw [scrub_bytes, ServicePilotWipe.exact checks.2.2]
  rfl

private theorem tail_bytes (x : XSt) (status : Nat) :
    bytes (execL exitOps (x.set 3 status)) = bytes x := rfl

private theorem tail_steps (x : XSt) : XSteps exitOps 0 x 16 (execL exitOps x) 16 :=
  run_seq exitOps [] exitOps [] x rfl (by decide)

/-- No assumption on how much the diagnostic operations change the two
ranges, or on incoming register values, readiness or prior cleanliness. -/
theorem terminalWith (diagnostics : XSt → XSt)
    (frame : ∀ y a, ¬Inside a → bytes (diagnostics y) a = bytes y a)
    (x : XSt) (boot calls serial : Nat) (ready : Nat → Bool) :
    Post x boot calls serial ready (runWith diagnostics x boot calls serial ready) := by
  let s := successRoute boot calls serial
  let y := before x s
  let z := scrub (diagnostics y)
  let r := observe s (bytes y) (bytes z) ready
  have clean : r = ServicePilotConsole.result pilot s true true ready := by
    simp only [r, observe, y, z, first_ok, scan_scrub]
  change Post x boot calls serial ready ⟨z, r.1, r.2, execL exitOps (z.set 3 r.2)⟩
  refine ⟨ServicePilotStart.routing checks.1 _ _ _, first_ok x s, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ServicePilotWipe.encoded checks.2.2, tail_steps _, rfl,
    fun q hq => ServicePilotWipe.registers (z.set 3 r.2) q hq⟩
  · rw [tail_bytes]; exact scan_scrub _
  · intro a ha
    rw [tail_bytes, scrub_at, ite_eq_left ha]
  · intro a ha
    rw [tail_bytes, scrub_at, ite_eq_right ha, frame _ _ ha]
    unfold y before
    split
    · rfl
    · rw [scrub_at, ite_eq_right ha]
  · rw [tail_bytes]
  · rw [clean]; exact ServicePilotConsole.bounded checks.2.1 _ _ _ _
  · have choice (v : Bool) : (if v then 16 else 17) = 16 ∨ (if v then 16 else 17) = 17 := by
      cases v <;> decide
    simp only [clean, clean_report]
    exact choice _
  · rw [clean]
    simpa only [s, successRoute, budget.1, budget.2, true_and] using
      ServicePilotStart.success checks.1 checks.2.1 checks.2.2 boot calls serial true true ready

theorem terminal (x : XSt) (boot calls serial : Nat) (ready : Nat → Bool) :
    Post x boot calls serial ready (run x boot calls serial ready) :=
  terminalWith id (fun _ _ _ => rfl) x boot calls serial ready

variable {x y : XSt} {boot calls serial : Nat} {ready : Nat → Bool} {o p : Output}

theorem Post.wiped (h : Post x boot calls serial ready o) :
    bytes o.out = ServicePilotWipe.wipe pilot (bytes x) := by
  funext a
  rw [← scrub_bytes, scrub_at]
  split
  · next ha => exact h.cleared a ha
  · next ha => exact h.outside a ha

/-- Fixed public observations and readiness determine the read count, status
and all 16 exit GPRs, even across different starting states and scratch use.
This says nothing about transmitted data, timing or microarchitectural state. -/
theorem Post.agree (h : Post x boot calls serial ready o) (k : Post y boot calls serial ready p) :
    (o.reads, o.status) = (p.reads, p.status) ∧ ∀ q, q < 16 → o.out.r q = p.out.r q := by
  have report {t u} (r : Post t boot calls serial ready u) :
      (u.reads, u.status) = ServicePilotConsole.result pilot (successRoute boot calls serial)
        true true ready := by
    simpa only [observe, r.earlyScan, r.finalScan] using r.observed
  have same := (report h).trans (report k).symm
  refine ⟨same, fun q hq => ?_⟩
  rw [h.registers q hq, k.registers q hq, (Prod.mk.inj same).2]

#print axioms checks
#print axioms scrub_bytes
#print axioms scan_iff
#print axioms dirty_first
#print axioms dirty_last
#print axioms terminalWith
#print axioms terminal
#print axioms Post.wiped
#print axioms Post.agree

end FormLang.Architecture.ServicePilotFinalScan
