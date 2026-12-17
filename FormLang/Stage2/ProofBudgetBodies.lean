import FormLang.Stage2.ProofBudgetWalk
import FormLang.Stage2.HostPortRealized
import FormLang.Stage2.HostPortReset
import FormLang.Stage2.HostPortLog
import FormLang.Stage2.HostPortPrintBounds
import FormLang.Stage2.ProofPortNative

/-!
# Construct all the reached service bodies for slot 21

The guard for port commands is not the implementation. Execute the dispatch,
return to the actual caller and continue with the registers and memory left
by that body. This is a possible returning Linux interaction: the reset and
stdout calls use successful OS replies. The corresponding reset and logging
lemmas separately cover failing replies through the exit request.
-/
namespace FormLang.Stage2.ProofGate.Port
open Artifact (Bytes)
open LinuxExec (State returnIP)
open LinuxSeed (address imageBase)
open HostPort (Window Stack Deep Action Realized Provides)
open HostedProof (St Event GuestCommand Clean Nested Recorded Projection)
open ProofDriver (RAM Invocation Trace)
open ProofDriver.Budget (ports audit Simulated)
open ProofSource (Plan)
open TermQuote (Snapshot)

variable {seed : Bytes} {fuel start ip exit : Nat} {files : Files} {dirty h : RAM} {p : Plan}
  {w : Window} {x y u z : State} {s : St} {e : Event} {es : List Event} {tr : Trace}
  {snap : Snapshot} {registers : Registers} {r : Invocation}

/-- Exactly one returning implementation at each actual site. The data
for a log is fixed by the proof caller, not by the simulated kernel. -/
inductive Body (seed : Bytes) (w : Window) (fuel : Nat) (e : Event) (ip : Nat) (x : State) :
    Nat → State → Prop where
  | reset {reply} (cmd : HostedProof.Reset e) (watch : HostPort.Reset.Watch w x reply)
      (ran : HostPort.Reset.Returned seed w e ip x reply) :
      Body seed w fuel e ip x 0x2c8 (HostPort.Reset.finish x reply)
  | print {a data y} (cmd : HostedProof.Print a data e)
      (ran : HostPort.Log.Service seed w e ip x data y) : Body seed w fuel e ip x 0x2a8 y
  | invoke {d : Deep w 248} {r y} (cmd : GuestCommand e)
      (ran : HostPort.Invoke.Run seed d e ip x y r) (limit : r.count ≤ fuel)
      (checked : Clean seed e.command r) : Body seed w fuel e ip x 0x348 y

abbrev impl (seed : Bytes) (w : Window) (fuel : Nat) : HostPort.Implementation :=
  fun _ => Body seed w fuel

/-- Only the prefix needs simulations. The enclosing visit identifies its
operations and the exact log data, even when the suffix cannot return. -/
theorem Visit.provide_simulated {pre : List Event} (v : Visit h (ports seed fuel) registers s es)
    (ok : LinuxSeed.verify seed = true) (src : From true files p) (input : ProofDriver.Input h p.emit)
    (stack : Stack w) (deep : Deep w 131072) (part : List.IsPrefix pre es)
    (sim : ∀ a ∈ pre, GuestCommand a → ∃ r, Simulated seed fuel a r) :
    Provides seed w (impl seed w fuel) [] pre := by
  intro earlier ev rest eq site state req
  have mem : ev ∈ pre := eq.symm ▸ List.mem_append_right _ (.head _)
  have hit : ev ∈ es := part.subset mem
  cases v.done.ordered.ops ev hit with
  | reset cmd =>
    obtain ⟨reply,watch,ran⟩ := req.reset_possible ok stack cmd
    exact ⟨_,_,.reset cmd watch ran,ran.endpoint⟩
  | print cmd =>
    have bounds := HostPort.Print.bounds src input v.done.ordered hit cmd
    obtain ⟨_,ran⟩ := req.log_possible ok stack cmd bounds (deep.shorten bounds.cap)
    exact ⟨_,_,.print cmd ran,ran.endpoint⟩
  | invoke cmd kept =>
    obtain ⟨_,old⟩ := sim ev mem cmd
    obtain ⟨_,_,ran,count,transfer⟩ := req.replay ok stack (deep.shorten (by decide)) cmd kept old.call old.fresh
    exact ⟨_,_,.invoke cmd ran (by rw [count]; exact old.limit) (transfer old.monitored),ran.endpoint⟩

theorem Visit.provide (v : Visit h (ports seed fuel) registers s es)
    (ok : LinuxSeed.verify seed = true) (src : From true files p) (input : ProofDriver.Input h p.emit)
    (fit : HostPort.Fits (n := 22) ⟨registers,h⟩) (tests : audit seed fuel h = true)
    (stack : Stack w) (deep : Deep w 131072) : Provides seed w (impl seed w fuel) [] es :=
  v.provide_simulated ok src input stack deep (List.prefix_refl _)
    (fun _ hit => ProofDriver.Budget.simulate ok tests fit v hit)

theorem recorded_of_simulated (sim : ∀ a ∈ es, GuestCommand a → ∃ r, Simulated seed fuel a r) :
    Recorded seed es := by
  intro ev hit cmd
  obtain ⟨r,old⟩ := sim ev hit cmd
  exact ⟨r,old.call,old.monitored⟩

theorem Visit.recorded (v : Visit h (ports seed fuel) registers s es)
    (ok : LinuxSeed.verify seed = true) (fit : HostPort.Fits (n := 22) ⟨registers,h⟩)
    (tests : audit seed fuel h = true) : Recorded seed es :=
  recorded_of_simulated (fun _ hit => ProofDriver.Budget.simulate ok tests fit v hit)

end FormLang.Stage2.ProofGate.Port
