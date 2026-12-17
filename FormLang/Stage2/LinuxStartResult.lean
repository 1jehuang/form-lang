import FormLang.Stage2.LinuxStartCommand
import FormLang.Stage2.HostedCompileBlame
import FormLang.Stage2.ProofUnifiedReceipt

/-!
# From a mounted build to the actual Linux exit

The bookkeeping layout used to phrase the old ingress ABI is not
supplied by a caller. The live service implementation uses the mapped
bytes reached from the Linux stack. Only the execution cutoff is
separate: if measuring the proof guests fails, this theorem does not
postulate that the compiler returned or that its verdict was negative.
-/
namespace FormLang.Stage2.LinuxStart
open Artifact (Bytes)
open LinuxExec (State returnIP)
open HostPort (Window Stack Deep view Event)
open HostPort.Nested (Isolated)
open HostedDriver (Build Origin Transfer St Conclusion HandOff Blame Motion service implementation depth)

variable {j : Build} {w : Window} {prog : Bytes} {x y z a b final : State}
  {t : St} {k : Transfer} {pc : Nat} {logs : List Event} {d : Deep w 256}

open HostedDriver (Receipt Judged)
open HostedCompile (Transaction)
open ProofGate (Claims Walk CheckedHeap FirstFault evidence)
open ProofDriver.Budget (ports)
variable {pre : List Event} {ev : Event} {file : Bytes} {snap : TermQuote.Snapshot}
universe v

/-- A pure witness for the auxiliary word-addressed path-copy view. This
layout is not used for physical loads, syscall arguments or guest RAM. -/
private def scratch : ProofGate.Ingress.Page :=
  ⟨⟨fun a => 8*a,fun _ => by simp,fun eq => by omega⟩,0,
    { m := { reg := fun _ => 0, mem := fun _ => 0, cr3 := 0, tlb := fun _ _ => none,
             btb := fun _ => none, specCtrl := 0 } },100000⟩

theorem blame (o : Origin j) (hand : HandOff j t k) : Blame k := by
  intro bad
  obtain ⟨pos,cap,addr,limit,bytes⟩ := hand.compiled.blame o.verified bad
  exact ⟨⟨pos,cap,limit,bytes⟩,addr⟩

theorem Loaded.outcome (l : Loaded j w prog x y z) (h : Setup j w prog x) :
    HostedDriver.Gap j (initial w z) ∨ ∃ final k logs, Command j w prog x final k logs := by
  rcases h.origin.transfer scratch (l.input h.paths) with gap | ⟨k,hand⟩
  · exact .inl gap
  obtain ⟨_,_,run⟩ := l.complete h hand (blame h.origin hand)
  exact .inr ⟨_,k,_,run⟩

/-- Recording the proof message and frame is meaningful even on rejection. -/
structure Decided (j : Build) (k : Transfer) (pre : List Event) (ev : Event)
    (snap : TermQuote.Snapshot) (file : Bytes) : Prop where
  calls : k.calls = pre ++ [ev]
  checked : Judged j k pre ev snap file

namespace Decided
variable (c : Decided j k pre ev snap file)
include c

theorem decision (o : Origin j) :
    (k.result 75 = 0 ↔ Walk j.plan ev.before (ports j.seed j.fuel) ∧
      Claims.{v} true j.files j.plan snap (evidence j.plan ev.before (ports j.seed j.fuel)) ∧
      CheckedHeap.{v} j.plan snap ev.before (ports j.seed j.fuel)) ∧
    (k.result 75 ≠ 0 ↔ FirstFault j.plan ev.before (ports j.seed j.fuel)) := by
  obtain ⟨_,_,_,front,post,_⟩ := c.checked.chain
  exact post.decision o.verified front.source

theorem no_file (o : Origin j) (fault : FirstFault j.plan ev.before (ports j.seed j.fuel))
    (h : Command j w prog x final k logs) :
    (final.reg .rdi).toNat = 1 ∧ k.packets = [] ∧ ∀ e ∈ k.issued ++ logs, e.command ≠ 20 := by
  have bad := (c.decision.{0} o).2.mpr fault
  obtain ⟨_,_,_,_,_,_,_,_,conclusion,_⟩ := h.chain
  exact ⟨h.exit.2.2.1.trans (ite_eq_right (fun pass : k.Passed => bad pass.1)),conclusion.no_publish bad⟩

end Decided

namespace Command
variable (h : Command j w prog x final k logs)
include h

theorem provenance : HostedCompile.Denied j.files ∧ k.result 75 ≠ 0 ∨
    ∃ pre ev snap file, Decided j k pre ev snap file := by
  obtain ⟨_,_,_,_,_,_,_,_,c,_⟩ := h.chain
  have run := c.hand.compiled
  generalize eq : k.calls = calls at run
  cases run with
  | stopped _ r =>
    refine .inl ⟨r.denied,?_⟩
    intro yes
    have := r.status
    change k.compiler.mem 75 = 0 at yes
    simp [yes] at this
  | judged checked => exact .inr ⟨_,_,_,_,eq,checked⟩

theorem refused (o : Origin j) (bad : k.result 75 ≠ 0) :
    (final.reg .rdi).toNat = 1 ∧ k.packets = [] ∧ (∀ e ∈ k.issued ++ logs, e.command ≠ 20) ∧
    (HostedCompile.Denied j.files ∨ ∃ pre ev snap file, Decided j k pre ev snap file ∧
      FirstFault j.plan ev.before (ports j.seed j.fuel)) := by
  obtain ⟨_,_,_,_,_,_,_,_,c,_⟩ := h.chain
  obtain ⟨empty,no⟩ := c.no_publish bad
  refine ⟨h.exit.2.2.1.trans (ite_eq_right (fun pass : k.Passed => bad pass.1)),empty,no,?_⟩
  rcases h.provenance with ⟨denied,_⟩ | ⟨_,_,_,_,tr⟩
  · exact .inl denied
  exact .inr ⟨_,_,_,_,tr,(tr.decision.{0} o).2.mp bad⟩

theorem submitted (o : Origin j) (yes : k.result 75 = 0) :
    ∃ pre ev snap file, Receipt j k pre ev snap file ∧ Decided j k pre ev snap file ∧
      ProofGate.receiptAny j.seed (ProofInbox.observations j.input.env) j.input.path
        (evidence j.plan ev.before (ports j.seed j.fuel)) file = true := by
  obtain ⟨_,_,_,_,_,_,_,_,c,_⟩ := h.chain
  obtain ⟨_,_,_,_,r⟩ := c.hand.receipt o yes
  exact ⟨_,_,_,_,r,⟨r.calls,r.transaction⟩,ProofGate.checksAny.mpr ⟨o.verified,_,o.loaded,r.replay⟩⟩

end Command

end FormLang.Stage2.LinuxStart
