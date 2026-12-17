import FormLang.Stage2.LinuxStartPartition

/-!
# Least possible audit limit at one Linux entry

Vary only the per-guest proof budget. First minimize over *all* completed
processes, then retarget a witness at the minimum. For an arbitrary
audited trace we prove only an upper bound on that minimum. Neither the
OS nor the logs nor the final CPU are assumed deterministic. An incomplete
audit supplies a physical prefix, not a timer in the executable, a verdict
or a process exit.
-/
namespace FormLang.Stage2.LinuxStart
open Artifact (Bytes)
open LinuxExec (State)
open HostPort (Window Event)
open HostedDriver (Build Transfer requestState)
open ProofDriver.Budget (peak peak_le)

universe v
variable {j : Build} {w : Window} {prog : Bytes} {x final : State} {k : Transfer}
  {logs : List Event} {n limit : Nat}

/-- The witnesses are local to this limit, not fixed in advance. -/
def CanComplete (j : Build) (w : Window) (prog : Bytes) (x : State) (limit : Nat) : Prop :=
  ∃ final k logs, Completed.{v} {j with fuel := limit} w prog x final k logs

private theorem least_limit {P : Nat → Prop} (somewhere : ∃ l, P l) :
    ∃ n, P n ∧ ∀ l, P l → n ≤ l := by
  obtain ⟨n,here⟩ := somewhere
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases earlier : ∃ l, l < n ∧ P l
    · obtain ⟨l,low,yes⟩ := earlier
      exact ih l low yes
    exact ⟨n,here,fun l yes => Nat.le_of_not_gt fun low => earlier ⟨l,low,yes⟩⟩

/-- A real compiler halt before the proof service, not a measurement gap. -/
structure AssemblyRefusal (j : Build) (final : State) (k : Transfer) (logs : List Event) : Prop where
  chain : ∃ t first last, k.calls = first ++ last ∧
    HostedCompile.Resolve.Frontend j.seed j.input j.world j.root j.files j.plan
      (requestState k.caller) t first ∧ HostedCompile.Stopped j.seed j.files t k.compiler last
  denied : HostedCompile.Denied j.files
  code : k.result 75 ∈ [34,35,36,37,99]
  no_proof : ∀ ev ∈ k.calls, ev.command ≠ 21
  exit : (final.reg .rdi).toNat = 1
  no_write : k.packets = [] ∧ ∀ ev ∈ k.issued ++ logs, ev.command ≠ 20

theorem Completed.audit_cases (run : Completed.{v} j w prog x final k logs) (setup : Setup j w prog x) :
    AssemblyRefusal j final k logs ∨ ∃ pre ev snap file, Decided j k pre ev snap file := by
  obtain ⟨_,_,_,_,_,_,_,_,c,_⟩ := run.command.chain
  have compiled := c.hand.compiled
  generalize eq : k.calls = calls at compiled
  cases compiled with
  | stopped front stop =>
    have bad : k.result 75 ≠ 0 := by
      intro yes
      have code : k.result 75 ∈ [34,35,36,37,99] := stop.status
      simp [yes] at code
    obtain ⟨one,nil,no,_⟩ := run.command.refused setup.origin bad
    refine .inl ⟨⟨_,_,_,eq,front,stop⟩,stop.denied,stop.status,?_,one,nil,no⟩
    rw [eq]
    exact List.forall_mem_append.mpr ⟨front.calls.not_proof,fun _ hit => (stop.calls _ hit).not_proof⟩
  | judged tx => exact .inr ⟨_,_,_,_,eq,tx⟩

/-- `least` ranges over arbitrary processes. `same` and `basis` keep a
single one. A zero bound need not exclude a decision with zero peak. -/
structure Threshold (j : Build) (w : Window) (prog : Bytes) (x : State) (n : Nat)
    (final : State) (k : Transfer) (logs : List Event) : Prop where
  least : ∀ l, CanComplete.{v} j w prog x l → n ≤ l
  same : ∀ l, n ≤ l → Completed.{v} {j with fuel := l} w prog x final k logs
  basis : (n = 0 ∧ AssemblyRefusal {j with fuel := 0} final k logs) ∨
    ∃ pre ev snap file,
      (∀ l, n ≤ l → Decided {j with fuel := l} k pre ev snap file ∧ peak j.seed l ev.before = n) ∧
      ∀ l, l < n → Limited {j with fuel := n} w prog x k pre ev l ∧
        Incomplete {j with fuel := l} w prog x

private theorem realize_minimum (setup : Setup j w prog x)
    (run : Completed.{v} {j with fuel := n} w prog x final k logs)
    (least : ∀ l, CanComplete.{v} j w prog x l → n ≤ l) :
    Threshold.{v} j w prog x n final k logs := by
  have base := setup.budget n
  rcases run.audit_cases base with stop | ⟨pre,ev,snap,file,d⟩
  · have all := run.before_proofs base stop.no_proof
    have zero := Nat.eq_zero_of_le_zero (least 0 ⟨_,_,_,all 0⟩)
    subst n
    exact ⟨least,fun l _ => all l,.inl ⟨rfl,stop⟩⟩
  have ok := setup.origin.verified
  have cap : peak j.seed n ev.before ≤ n := peak_le ok
  have atPeak := (d.same_run_iff (other := peak j.seed n ev.before) base run).mpr (Nat.le_refl _)
  have floor := least _ ⟨_,_,_,atPeak⟩
  refine ⟨least,fun l le => (d.same_run_iff (other := l) base run).mpr (Nat.le_trans cap le),
    .inr ⟨pre,ev,snap,file,?_,?_⟩⟩
  · intro l le
    have next := d.retarget ok (Nat.le_trans cap le)
    have stable := ProofDriver.Budget.peak_eq ok d.measured.2 d.measured.1 next.measured.1
    exact ⟨next,stable.trans (Nat.le_antisymm cap floor)⟩
  intro l low
  have cut := d.limited run (Nat.lt_of_lt_of_le low floor)
  exact ⟨cut,cut.incomplete⟩

/-- All limits, starting from the very same Linux state. The first branch
does not assert divergence. The second guarantees one available process
above the threshold, without excluding other executions there. -/
theorem Setup.threshold (setup : Setup j w prog x) :
    (∀ l, Incomplete {j with fuel := l} w prog x ∧ ¬ CanComplete.{v} j w prog x l) ∨
    ∃ n final k logs, Threshold.{v} j w prog x n final k logs := by
  by_cases any : ∃ l, CanComplete.{v} j w prog x l
  · obtain ⟨n,⟨final,k,logs,run⟩,least⟩ := least_limit any
    exact .inr ⟨n,final,k,logs,realize_minimum setup run least⟩
  left
  intro l
  have no : ¬ CanComplete.{v} j w prog x l := fun h => any ⟨l,h⟩
  exact ⟨(setup.budget l).process.{v}.resolve_right no,no⟩

namespace Threshold
variable (h : Threshold.{v} j w prog x n final k logs)
include h

theorem canComplete_iff (l : Nat) : CanComplete.{v} j w prog x l ↔ n ≤ l :=
  ⟨h.least l,fun le => ⟨_,_,_,h.same l le⟩⟩

/-- Below a positive minimum even a different completion is impossible.
All cuts come from the same decision reached at the minimum. -/
theorem positive (pos : 0 < n) :
    ∃ pre ev snap file, Decided {j with fuel := n} k pre ev snap file ∧ peak j.seed n ev.before = n ∧
      ∀ l, l < n → Limited {j with fuel := n} w prog x k pre ev l ∧
        Incomplete {j with fuel := l} w prog x ∧ ¬ CanComplete.{v} j w prog x l := by
  obtain ⟨pre,ev,snap,file,above,below⟩ := h.basis.resolve_left (fun stop => Nat.ne_of_gt pos stop.1)
  obtain ⟨d,eq⟩ := above n (Nat.le_refl _)
  refine ⟨pre,ev,snap,file,d,eq,?_⟩
  intro l low
  obtain ⟨cut,gap⟩ := below l low
  exact ⟨cut,gap,mt (h.least l) (Nat.not_le.mpr low)⟩

variable {y : State} {t : Transfer} {es : List Event}

/-- Uniqueness of the minimum does not require uniqueness of the witness. -/
theorem unique {m : Nat} (other : Threshold.{v} j w prog x m y t es) : n = m :=
  Nat.le_antisymm (h.least m ⟨_,_,_,other.same m (Nat.le_refl _)⟩)
    (other.least n ⟨_,_,_,h.same n (Nat.le_refl _)⟩)

/-- A competitor's own exact bound (`Decided.same_run_iff`) gives an
upper bound on the global minimum. No equality is asserted. -/
theorem le_peak {pre ev snap file} (setup : Setup j w prog x)
    (run : Completed.{v} {j with fuel := limit} w prog x y t es)
    (d : Decided {j with fuel := limit} t pre ev snap file) : n ≤ peak j.seed limit ev.before := by
  have exactRun := d.same_run_iff (other := peak j.seed limit ev.before) (setup.budget limit) run
  exact h.least _ ⟨_,_,_,exactRun.mpr (Nat.le_refl _)⟩

end Threshold
end FormLang.Stage2.LinuxStart
