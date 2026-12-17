import FormLang.Stage2.ProofBudgetNative

/-!
# Service evidence up to an audited cut in a slot-21 visit

Logical lowering needs a word bound on the entire visit, including dummy
replies after the cut. Only earlier guest dispatches need to have returned
and passed their monitors. Nothing here provides a body at or after the cut.
-/
namespace FormLang.Stage2.ProofGate.Port
open Artifact (Bytes)
open HostPort (Window Stack Deep Fragment Provides)
open HostedProof (St Event GuestCommand Dispatch Op Recorded)
open ProofDriver (RAM)
open ProofDriver.Budget (ports clear Simulated)
open ProofSource (Plan)

variable {seed : Bytes} {fuel : Nat} {files : Files} {h : RAM} {p : Plan}
  {w : Window} {s : St} {pre es : List Event} {registers : Registers}

theorem Visit.logical_replies (v : Visit h (ports seed fuel) registers s es) :
    HostPort.Replies es :=
  ProofDriver.Budget.logical_replies v.done.ordered

private theorem service_fragment {history : List Event} (ops : ∀ a ∈ pre, Op a)
    (calls : Recorded seed pre) : Fragment (service seed) history pre := by
  refine ⟨?_,fun a hit => (ops a hit).command,fun a hit => (ops a hit).reply hit calls⟩
  induction pre generalizing history with
  | nil => exact .nil
  | cons a rest ih =>
    exact .cons ⟨ops a (.head _),calls a (.head _)⟩
      (ih (fun e hit => ops e (.tail _ hit)) (fun e hit => calls e (.tail _ hit)))

/-- The provider realizes the audited prefix at each actual request, with
the same possible successful reset and log replies as `Visit.provide`.
The last conjunct is only for lowering the logical caller. -/
theorem Visit.prefix_provide (v : Visit h (ports seed fuel) registers s es)
    (ok : LinuxSeed.verify seed = true) (src : From true files p) (input : ProofDriver.Input h p.emit)
    (fit : HostPort.Fits (n := 22) ⟨registers,h⟩) (stack : Stack w) (deep : Deep w 131072)
    (part : List.IsPrefix pre es)
    (early : ∀ a ∈ pre, GuestCommand a → ∃ j g,
      Dispatch a.command g (ports seed fuel j a.command g) a ∧ clear seed fuel a.command g = true) :
    Fragment (service seed) [] pre ∧ Provides seed w (impl seed w fuel) [] pre ∧
      HostPort.Replies es := by
  have bounded := v.path.requests fit v.logical_replies
  have sim : ∀ a ∈ pre, GuestCommand a → ∃ r, Simulated seed fuel a r := by
    intro a hit guest
    obtain ⟨_,_,dispatch,test⟩ := early a hit guest
    exact ProofDriver.Budget.simulate_dispatch ok (bounded a (part.subset hit)) dispatch test
  have ops : ∀ a ∈ pre, Op a := fun a hit => v.done.ordered.ops a (part.subset hit)
  exact ⟨service_fragment ops (recorded_of_simulated sim),
    v.provide_simulated ok src input stack deep part sim,v.logical_replies⟩

end FormLang.Stage2.ProofGate.Port
