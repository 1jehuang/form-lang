import FormLang.Architecture.ServiceKernelGate
import FormLang.Architecture.ServiceFinish

/-! Supervisor projections for the same service. IRQ histories and completed
serial rows are explicit inputs, not derived from a physical boot. -/
namespace FormLang.Architecture.ServiceKernel
open Backend.X64 BootNativeExecution ServiceCertificate Sys

structure Ledger (ι : Type) where
  used : ι → Nat
  left : ι → Nat

structure Interrupt (ι : Type) where
  caller : ι
  timer : Bool
  keep : Bool

variable {ι : Type}

def Conserved (initial : ι → Nat) (s : Ledger ι) := ∀ i, s.used i + s.left i = initial i

/-- `c` counts the generated dispatcher, not interrupt delivery or handler work. -/
def scheduling [DecidableEq ι] (initial : ι → Nat) : Spec (Ledger ι) (Interrupt ι) where
  init s := ∀ i, s.used i = 0 ∧ s.left i = initial i
  safe := Conserved initial
  enabled s a := 0 < s.left a.caller
  next s a u c := (c.get .instr = 4 ∨ c.get .instr = 5) ∧
    (a.timer → s.left a.caller = 1 → a.keep = false) ∧
    ∀ i, if a.caller = i ∧ a.timer then
      u.used i = s.used i + 1 ∧ u.left i + 1 = s.left i
    else u.used i = s.used i ∧ u.left i = s.left i
  initial _ h i := by rw [(h i).1,(h i).2,Nat.zero_add]
  preserve _ _ _ _ h _ step i := by
    have eq := h i
    have d := step.2.2 i
    split at d <;> omega

variable {length : Nat} {h : History length} (tr : BootIRQBudget.Trace h)

def ledger (k : Nat) : Ledger Bool := ⟨fun i => tr.ticks i k,tr.remaining k⟩

theorem interrupt_start : (scheduling (tr.remaining 0)).init (ledger tr 0) :=
  fun _ => ⟨rfl,rfl⟩

theorem interrupt_step (k : Nat) (hk : k < length) :
    let d := scheduling (tr.remaining 0)
    let a : Interrupt Bool := ⟨h.caller k,tr.timer k,h.keep k⟩
    d.safe (ledger tr k) ∧ d.enabled (ledger tr k) a ∧
    d.next (ledger tr k) a (ledger tr (k+1)) (h.cost k) ∧
    h.retired k = (h.cost k).get .instr + 4 ∧
    (a.keep = false → ∀ j, k < j → j < length → a.caller ≠ h.caller j) := by
  have cost := h.cost_mapping k hk
  refine ⟨fun i => (tr.conservation i k (by omega)).1,tr.positive hk,⟨?_,?_,?_⟩,cost,
    fun off _ lt hj => BootIRQBudget.Trace.no_retry (h := h) lt hj off⟩
  · have n := h.native_count k hk
    unfold Dispatch.ticks at n
    split at n <;> omega
  · intro tick last
    have zero : tr.remaining k (h.caller k) = 1 := last
    have vec := of_decide_eq_true tick
    rw [tr.decision k hk,BootInterrupt.decision,vec,tr.word k hk,zero]
    rfl
  · intro i
    have before := (tr.conservation i k (by omega)).1
    have after := (tr.conservation i (k+1) hk).1
    have count : tr.ticks i (k+1) = tr.ticks i k +
        (if h.caller k = i ∧ tr.timer k then 1 else 0) := rfl
    simp only [ledger]
    split <;> rename_i test <;> simp [test] at count <;> omega

/-- The fuel bound concerns dispatcher calls. The instruction sum covers
the same segments as ServiceCapstone.progress, not the complete boot. -/
theorem boot_schedule {b uart} (ok : ServiceCapstone.check b = some uart)
    (r : Runs b) (keep : Nat → Bool) (fuel : Nat) (enough : 8 ≤ fuel) :
    let len := count (BootImageEntry.prepare b) keep fuel
    ∃ run : History len, run.keep = keep ∧ ∀ irq : BootIRQBudget.Trace run,
      (∀ i, irq.remaining 0 i = ServiceCapstone.ticks b i) → run.yields irq.timer len ≤ 2 →
      run.Finished ∧ len ≤ 8 ∧ r.k + r.n + 22566 + History.total run.retired len ≤ 47172 ∧
      (scheduling (ServiceCapstone.ticks b)).init (ledger irq 0) ∧
      ∀ k, k < len →
        let d := scheduling (ServiceCapstone.ticks b)
        let a : Interrupt Bool := ⟨run.caller k,irq.timer k,run.keep k⟩
        d.enabled (ledger irq k) a ∧ d.next (ledger irq k) a (ledger irq (k+1)) (run.cost k) ∧
        d.safe (ledger irq (k+1)) := by
  obtain ⟨run,eq,hist⟩ := ServiceCapstone.progress ok r keep fuel enough
  refine ⟨run,eq,fun irq start yields => ?_⟩
  obtain ⟨done,bound,price⟩ := hist irq start yields
  refine ⟨done,bound,price,?_,?_⟩
  · rw [← funext start]; exact interrupt_start irq
  · intro k hk
    rw [← funext start]
    obtain ⟨safe,en,step,_⟩ := interrupt_step irq k hk
    exact ⟨en,step,(scheduling (irq.remaining 0)).preserve _ _ _ _ safe en step⟩

/-- All finite reporting traces, including malformed exits and faults. -/
theorem reporting {b uart} (ok : ServiceCapstone.check b = some uart) (fs : List Receipt.Frame) :
    (Receipt.program b).map (fun p => BootFaultPolicy.run p fs) =
      some (BootFaultPolicy.render (BootFaultPolicy.project fs).1 (BootFaultPolicy.project fs).2) :=
  BootFaultPolicy.checked_run (gate (ServicePolicy.admission_iff.mp (ServiceCapstone.accepted ok).1).1).2 fs

/-- Connect the actual Form result registers, not a supplied oracle value,
to the released response under the completed-row and UART progress contracts. -/
theorem observed {b uart B lsr} (ok : ServiceCapstone.check b = some uart)
    (exit : Guest.Exit.check b) (w : BootSerialReturn.Within B lsr) (p : ServiceRun.Pair b B lsr)
    (e : Execution (by decide) (request b .a) (initial b .a)) :
    Retired e ∧ ∃ j a, ServiceFinish.observe p = some (uart,33,j) ∧
      j ≤ p.a.t.reads + p.d.t.reads + 15*B ∧ released b 33 uart = some (a,some 255) ∧
      KInvoke.receipt e.result = a.elim .invalid Sys.KService.Response.result := by
  obtain ⟨j,out,bound,_,release⟩ := ServiceFinish.result ok exit w p
  have r := ((admitted ok).2 .a).2.2 e
  exact ⟨r.1,j,answer b .a,out,bound,release,r.2⟩

end FormLang.Architecture.ServiceKernel
