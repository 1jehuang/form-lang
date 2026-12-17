import FormLang.Stage2.ProofBudgetNative
import FormLang.Stage2.ProofBudgetStability
import FormLang.Stage2.ProofHostPipeline

/-!
# From mounted input to a measured driver and file installation

The external inputs do not include job replies. A single unsigned
instruction budget, the verified bytes and the actual staged arguments
determine every guest return and arithmetic check. Insufficient execution
evidence is reported separately, not as a claim about what the compiler
printed or published. Neither a positive checker verdict nor a successful
installation is required. This construction does not claim that an OS
will always service reset and stdout requests, or that the calls in the
outer compiler were made by a single uninterrupted launcher trace.
-/
namespace FormLang.Stage2.ProofGate.Toolchain
open Scalar (Host Argument)
open ProofDriver
open HostPort (Window)
open HostedFile (ReadReplies WriteReplies)
open HostPath (Parts)

universe u
variable {b : Host} {v : Window} {d : Work} {c : Check} {fuel : Nat} {rd : ReadReplies}
  {after : Bool × HostPath.Files}

/-- Discard the abstract port argument of the earlier algorithm. -/
def scheduled (b : Host) (fuel : Nat) : Host := {b with io := Budget.ports b.seed fuel}

theorem scheduled_boot (boot : Vector.Boot b v) (fuel : Nat) : Vector.Boot (scheduled b fuel) v :=
  ⟨boot.mounted,boot.mapping,boot.entry,boot.hardware⟩

structure Measured (b : Host) (v : Window) (d : Work) (c : Check) (fuel : Nat) : Prop where
  checked : Checked b v d c
  schedule : b.io = Budget.ports b.seed fuel
  audit : Budget.audit b.seed fuel d.jobs = true
  physical : Port.Direct b.seed c.window fuel (Port.stage c.window c.entry d.plan d.snapshot)
    d.jobs c.named c.events c.trace c.final

theorem Measured.stable (m : Measured b v d c fuel) {more : Nat} (le : fuel ≤ more) :
    Budget.audit b.seed more d.jobs = true ∧
    read (HostPort.view c.window c.final).mem 12005 7 = status (d.jobs 12000)
      (ProofDriver.run d.jobs (Budget.ports b.seed more)) := by
  obtain ⟨checked,same⟩ := Budget.stable m.checked.made.verified m.checked.made.prepared.input m.audit le
  exact ⟨checked,by rw [same,← m.schedule]; exact m.checked.machine.words⟩

theorem Built.measured (a : Built b v d) (schedule : b.io = Budget.ports b.seed fuel)
    (bounded : HostPort.Bounded b.dirty) (tests : Budget.audit b.seed fuel d.jobs = true) :
    ∃ c, Measured b v d c fuel := by
  obtain ⟨x,s,es,t,y,machine,physical⟩ :=
    Port.execute_budget a.verified a.source a.fit bounded a.prepared tests
  rw [← schedule] at machine
  exact ⟨⟨_,x,s,es,t,y⟩,⟨a,machine⟩,schedule,tests,physical⟩

/-- Retain the implemented body at the very same proof flag used by the
client, including a checker refusal and a storage failure. -/
inductive Execution (b : Host) (v : Window) (fuel : Nat) (rd : ReadReplies) :
    Bool × HostPath.Files → Prop where
  | stopped (no : Stopped b) : Execution b v fuel rd b.unchanged
  | denied {d : Work} {c : Check} (ran : Measured b v d c fuel) (no : c.send b d = false) :
      Execution b v fuel rd b.unchanged
  | served {d : Work} {c : Check} {o : Output} {after : Bool × HostPath.Files} (ran : Measured b v d c fuel) (sent : Served b v rd d c o after) :
      Execution b v fuel rd after

theorem Execution.result (e : Execution b v fuel rd after) : Result b v rd after := by
  cases e with
  | stopped h => exact .stopped h
  | denied m no => exact .denied m.checked no
  | served _ s => exact .served s

theorem Execution.success (e : Execution b v fuel rd after) (boot : Vector.Boot b v)
    (yes : after.1 = true) : ∃ d c o dest, Measured b v d c fuel ∧ Success.{u} b v rd after d c o dest := by
  cases e with
  | stopped | denied => exact False.elim (Bool.false_ne_true yes)
  | served ran sent =>
    have flag := sent.accepted.mpr yes
    obtain ⟨dest,proof⟩ := sent.installed flag
    exact ⟨_,_,_,dest,ran,ran.checked.made.feed boot,sent,flag,proof.flag,sent.buffer,proof,
      proof.claims.2.1,proof.claims.2.2,proof.cold,fun _ _ _ => proof.unique⟩

/-- A real stopped build, a measured driver result, or a concrete missing
bounded run / arithmetic check on a job the walk actually reached. -/
theorem measure (boot : Vector.Boot b v) (fuel : Nat) (bounded : HostPort.Bounded b.dirty)
    (target : Target (scheduled b fuel) v) (fits : Representable (scheduled b fuel) v)
    (rd : ReadReplies) :
    (∃ d, Built (scheduled b fuel) v d ∧ Budget.Incomplete b.seed fuel d.jobs) ∨
      ∃ after, Execution (scheduled b fuel) v fuel rd after := by
  obtain ⟨_,stop|⟨d,built⟩⟩ := dispatch (scheduled_boot boot fuel)
  · exact .inr ⟨_,.stopped stop⟩
  cases tests : Budget.audit b.seed fuel d.jobs with
  | false => exact .inl ⟨d,built,(Budget.incomplete_iff boot.mounted.verified).mpr tests⟩
  | true =>
    obtain ⟨check,ran⟩ := built.measured (fuel := fuel) rfl bounded tests
    right
    cases pass : check.send (scheduled b fuel) d with
    | false => exact ⟨_,.denied ran pass⟩
    | true =>
      obtain ⟨_,_,out⟩ := ran.checked.output pass target fits rd
      exact ⟨_,.served ran out⟩

/-- The resource condition is needed only after a successful compilation.
It does not require that a job succeeds, or even that a job is present. -/
def Adequate (b : Host) (v : Window) (fuel : Nat) :=
  ∀ ⦃d⦄, Built (scheduled b fuel) v d → Budget.audit b.seed fuel d.jobs = true

theorem measured_pipeline (boot : Vector.Boot b v) (reads : HostedFile.Ingress.Ready b.reads)
    (bounded : HostPort.Bounded b.dirty) (enough : Adequate b v fuel)
    (target : Target (scheduled b fuel) v) (fits : Representable (scheduled b fuel) v)
    (rd : ReadReplies) (wr : WriteReplies) :
    HostedFile.Ingress.Runs b.seed b.reads b.world wr ∧
    ∃ after, Execution (scheduled b fuel) v fuel rd after ∧
      (after.1 = false → Failure (scheduled b fuel) v rd after ∧
        ∀ dest, Argument b dest → b.read after dest = b.read b.unchanged dest) ∧
      (after.1 = true → ∃ d c o dest, Measured (scheduled b fuel) v d c fuel ∧
        Success.{u} (scheduled b fuel) v rd after d c o dest) := by
  have input := HostedFile.Ingress.survey boot.mounted.verified boot.mounted.honest
    boot.mounted.survey reads wr
  rcases measure boot fuel bounded target fits rd with ⟨_,built,problem⟩ | ⟨after,e⟩
  · cases (enough built).symm.trans ((Budget.incomplete_iff boot.mounted.verified).mp problem)
  have ready := scheduled_boot boot fuel
  exact ⟨input,after,e,fun no => ⟨e.result.failed ready no,
    fun _ arg => e.result.outcome.preserved no ⟨arg.path,arg.split,arg.lo,arg.off⟩⟩,e.success ready⟩

end FormLang.Stage2.ProofGate.Toolchain
