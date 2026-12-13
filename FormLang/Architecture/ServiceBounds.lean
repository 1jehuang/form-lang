import FormLang.Architecture.ServicePolicy
import FormLang.Architecture.BootIRQBudget
import FormLang.Architecture.BootQuotaChain
import FormLang.Architecture.BootResumeMemory
import FormLang.Backend.X64GuestAccess
import FormLang.Backend.X64BitsetPlan
import FormLang.Sys.KScrubPlans

/-!
# Paired proof obligations on a common checked image

Bounds cover only two guest bodies, two scrub wrappers to RET and the native
dispatcher bodies. Each transition system retains its own entry contract.
In particular a hardware refinement must still join these segment boundaries.
-/
namespace FormLang.Architecture.ServiceBounds
open Backend.X64 Guest Sys KBootPages ServiceCertificate ServicePolicy

/-- A peer may run for arbitrarily many finite `Rounds`. Its data operations
are low-address operations with the flushing CR3 policy of BootResumeMemory. -/
theorem peer_rounds {b uart} (h : checkedWire b = some uart) (t : Tenant) {m}
    (rs : BootResumeMemory.Rounds b t (Low.input b t (BootCacheLive.imageMem b)).m m) :
    Low.Hit t m ∧ ∀ i, i < (job b t).code.length →
      m.mem (Placement.dataPA t + 24 + 8*i) = KInvoke.loadCode (job b t).code i := by
  have ok := (admission_iff.mp h).1
  have a := inputs ok t
  have page := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp a.image).1).1
  obtain ⟨_,hit,eq⟩ := rs.safe (BootResumeMemory.guest_initial page t)
  refine ⟨hit,?_⟩
  intro i hi
  have len := a.len
  have own : privateByte t (Placement.dataPA t + 24 + 8*i) := by
    unfold privateByte Placement.dataPA; omega
  exact (eq _ own).trans (((Low.ready a (BootCacheLive.imageMem b)).payload i hi).trans (a.payload i hi))

theorem load {b uart t x p y k d a} (h : checkedWire b = some uart)
    (e : Low.Entry b t (job b t) x)
    (r : Resume.Trace t (job b t).code.length 0 x p y k)
    (f : fetchX guestProgram p = some (.ld d a)) :
    ∃ j, Guest.Access.Read b t (job b t) p y d a j :=
  Guest.Access.resumed_load (inputs (admission_iff.mp h).1 t) e r f

/-- Recover both charges after arbitrary supported interleavings and prove
that no old-generation operation is accepted in the terminal state. -/
theorem conservation {b uart} (h : checkedWire b = some uart)
    (scratch : Nat → Nat) (first : Bool) (xs ys : List BootQuotaChain.Action) :
    let m := BootPair.initialWord b
    Nonempty (BootQuotaChain.Chain scratch m first xs ys) ∧
    ∀ c : BootQuotaChain.Chain scratch m first xs ys, ∀ i,
      KBootQuota.Held c.terminal i (job b (KBootQuota.job i)).code.length true ∧
      BootQuotaChain.NoReplay c.terminal i := by
  intro m
  have ok := (admission_iff.mp h).1
  have eq (i) : KBootQuota.gas b i = (job b (KBootQuota.job i)).code.length :=
    (KBootQuota.gas_word b i).trans (inputs ok _).gas
  constructor
  · apply (BootQuotaChain.possible ..).mpr
    intro i
    change KBootQuota.gas b i ≤ 256
    rw [eq]; exact (inputs ok _).len
  · intro c i
    obtain ⟨_,_,_,_,_,_,_,both⟩ := BootQuotaChain.safe (gate ok).1 (fun _ => rfl) c
    rw [← eq]; exact ⟨(both i).1,(both i).2.2⟩

/-- The public service sentinel has one byte. Count two guest bodies and
both resets, omitting RET. This does not charge initialization or scheduling. -/
theorem paired_budget {b uart} (h : checkedWire b = some uart) (probe : sentinel b)
    (r : Runs b) : r.k + r.n + 22566 ≤ 47101 := by
  have ok := (admission_iff.mp h).1
  have bnd := (price ok r).1
  have l := (inputs ok .a).len
  have right := (inputs ok .b).count
  simp only [sentinel,word,Bool.and_eq_true,beq_iff_eq] at probe
  omega

open BootNativeExecution in
/-- Two 3-tick budgets and at most two continuing yields. The trace
assumption binds keep decisions to normalized frames and preserved budgets.
This is a sum of segment costs, not an assertion that every path has returned. -/
theorem dispatch_budget {b uart} (ok : checkedWire b = some uart) (probe : sentinel b)
    (r : Runs b) (initial : XSt) (keep : Nat → Bool) (fuel : Nat)
    (start : Concurrent.Init BootPair.system (Dispatch.Low.view initial))
    (ready : Translation initial) (h : BootIRQBudget.Trace (drive initial keep fuel start ready))
    (ticks : ∀ i, h.remaining 0 i = 3) (enough : 8 ≤ fuel)
    (yields : (drive initial keep fuel start ready).yields h.timer (count initial keep fuel) ≤ 2) :
    let run := drive initial keep fuel start ready
    let n := count initial keep fuel
    run.Finished ∧ n ≤ 8 ∧ r.k + r.n + 22566 + History.total run.retired n ≤ 47172 := by
  obtain ⟨done,calls,cost⟩ := BootIRQBudget.retirement initial keep fuel 2 start ready h
    (by rw [ticks,ticks]; exact enough) yields
  rw [ticks,ticks] at calls cost
  have bound := paired_budget ok probe r
  exact ⟨done,calls,Nat.add_le_add bound cost⟩

end FormLang.Architecture.ServiceBounds
