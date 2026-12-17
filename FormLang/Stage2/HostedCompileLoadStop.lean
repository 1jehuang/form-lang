import FormLang.Stage2.HostedCompileEarly
import FormLang.Stage2.HostedCompileGuardFailure
import FormLang.Stage2.HostedCompileLoadFailure

/-!
# The first failure of the ordinary mounted compiler

Keep the source reason, reached machine, command list and final diagnostic
in a single derivation. In particular the two failures that report 27
need not have the same service history. A long pathname enters the file
slot but never reaches an OS packet. This classification is exhaustive
for failed loads, not for rejected module syntax.
-/
namespace FormLang.Stage2.HostedCompile
open Artifact (Bytes)
open ProofInbox (Directory Root observations load ReadRounds sibling)
open ProofInbox.Metadata (Inputs)
open ProofImports (File Resolved)
open ProofJobs (Cells)
open Resolve (BadRead FailedSibling FailedGuard LongRead ReachedRounds GuardStopped RoundRejected
  SiblingStopped Mounted Initial Schedule names filesAt)

variable {seed : Bytes} {e : Inputs} {world : Directory} {r : Root} {s t z : St}
  {files before : List File} {name imp root : Cells} {later : List Cells}
  {es fs tail : List Event} {ev : Event} {code count : Nat}

inductive LoadStop (seed : Bytes) (e : Inputs) (world : Directory) (r : Root) (s z : St) :
    List Event → Prop where
  | root {ev : Event} : ProofInbox.source (observations e.env) e.path 3500000 131072 = none →
      BadRead e world e.path ev → RootCopy.Failed ev.after →
      z.mem = Isa.upd ev.after 75 (if ev.after 50005 = 1 then 21 else 64) → LoadStop seed e world r s z [ev]
  | resolver {files : List File} {es : List Event} : RoundRejected seed e world r files s z es → LoadStop seed e world r s z es
  | sibling {files before : List File} {name : Cells} {later : List Cells} {u : St}
      {pre mid : List Event} {ev : Event} : ReadRounds (observations e.env) e.path r files →
      FailedSibling e r files before name later → ReachedRounds seed e world r files s u pre →
      SiblingStopped seed e world r before name u z mid ev → LoadStop seed e world r s z ((pre ++ mid) ++ [ev])
  | guard {files before : List File} {name : Cells} {later : List Cells} {u : St}
      {pre mid tail : List Event} : ReadRounds (observations e.env) e.path r files →
      FailedGuard e r files before name later → ReachedRounds seed e world r files s u pre →
      GuardStopped seed e world r before name u z mid tail → LoadStop seed e world r s z ((pre ++ mid) ++ tail)

theorem LoadStop.failed (h : LoadStop seed e world r s z es) (valid : r.Valid e.path) :
    load (observations e.env) e.path = none := by
  apply (Resolve.loadFailure_iff valid).mpr
  cases h with
  | root no => exact .inl no
  | resolver h => exact .inr (.inl ⟨_,h.source⟩)
  | sibling rounds bad => exact .inr (.inr (.inl ⟨_,_,_,_,rounds,bad⟩))
  | guard rounds bad => exact .inr (.inr (.inr ⟨_,_,_,_,rounds,bad⟩))

theorem LoadStop.range (h : LoadStop seed e world r s z es) :
    (21 ≤ z.mem 75 ∧ z.mem 75 ≤ 27) ∨ z.mem 75 = 64 := by
  cases h with
  | root _ _ _ mem => rw [mem,Isa.upd,ite_eq_left rfl]; split <;> omega
  | resolver h => exact .inl h.range
  | sibling _ _ _ h => have := h.status; omega
  | guard _ _ _ h => have := h.status; omega

variable (ok : LinuxSeed.verify seed = true) (page : ProofGate.Ingress.Page) (wr : HostedFile.WriteReplies)
  (mount : Mounted e world) (initial : Initial e r s) (literal : s.mem 1013 = 300157)
include ok page wr mount initial literal

theorem earlyGuard (rounds : ReadRounds (observations e.env) e.path r files)
    (bad : FailedGuard e r files before name later) :
    ∃ z u pre mid tail, Early seed e world s z ((pre ++ mid) ++ tail) ∧
      ReachedRounds seed e world r files s u pre ∧ GuardStopped seed e world r before name u z mid tail := by
  obtain ⟨u,pre,h⟩ := Resolve.reachRounds ok page wr mount initial rounds
  have actual := (h.args 1013 (by unfold Resolve.DriverWord; decide)).trans literal
  obtain ⟨z,mid,tail,c⟩ := Resolve.failGuard ok page wr mount rounds bad h.toHeld (.inr (by omega))
  have := c.status
  refine ⟨z,u,pre,mid,tail,⟨?_,h.args.trans c.args,by omega,?_,_,_,tail,h.calls.append c.calls,rfl,?_⟩,h,c⟩
  · rw [List.append_assoc]; exact h.path.trans c.path
  · rw [admission,Resolve.load_none_of_step rounds bad.step_none]; rfl
  rcases c.last with done | ⟨ev,single,last⟩
  · exact .inl done
  exact .inr ⟨ev,single,.inr last⟩

theorem earlyLoad : load (observations e.env) e.path = none ↔
    ∃ z es, Early seed e world s z es ∧ LoadStop seed e world r s z es := by
  refine ⟨fun failed => ?_,fun ⟨_,_,_,h⟩ => h.failed initial.valid⟩
  rcases (Resolve.loadFailure_iff initial.valid).mp failed with
    root | ⟨_,resolver⟩ | ⟨_,_,_,_,rounds,bad⟩ | ⟨_,_,_,_,rounds,bad⟩
  · obtain ⟨z,ev,run,read,why,mem⟩ := earlyRootExact (seed := seed) (wr := wr) page mount initial root
    exact ⟨z,[ev],run,.root root read why mem⟩
  · obtain ⟨z,es,run,h⟩ := earlyRoundsExact (wr := wr) ok page mount initial resolver
    exact ⟨z,es,run,.resolver h⟩
  · obtain ⟨z,_,_,_,_,run,h,c⟩ := earlySiblingExact (wr := wr) ok page mount initial rounds bad
    exact ⟨z,_,run,.sibling rounds bad h c⟩
  obtain ⟨z,_,_,_,_,run,h,c⟩ := earlyGuard ok page wr mount initial literal rounds bad
  exact ⟨z,_,run,.guard rounds bad h c⟩

end FormLang.Stage2.HostedCompile
