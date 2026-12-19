import FormLang.Stage2.ProofBudgetBodies
import FormLang.Stage2.HostPortGuestWitness
import FormLang.Stage2.ProofHostArena

/-!
# Slot 21, with physical executions behind every caller action

The projection used for the arithmetic, heap and claim theorems is chosen
after running the bodies. Its guest invocations are the ones on the common
translation, with the actual post-prologue blank homes and the same RAM
at the guest return and the service RET. The earlier sparse execution is
only a certificate of bounded return, not the projected checker trace.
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

abbrev Thread (seed : Bytes) (w : Window) (fuel : Nat) :=
  Realized seed w (service seed) (impl seed w fuel)

/-- Locate the actual call with both adjacent caller stretches. -/
def Appears (seed : Bytes) (w : Window) (fuel start : Nat) (x y : State)
    (es : List Event) (cmd : Nat) (r : Invocation) : Prop :=
  Clean seed cmd r ∧ r.count ≤ fuel ∧ ∃ pre ev rest site caller a b post, ∃ d : Deep w 248,
    es = pre ++ ev :: rest ∧ ev.command = cmd ∧
    Thread seed w fuel [] start x (site+31) caller pre ∧
    Action seed w (service seed) pre ev site caller a 0x348 b post ∧
    HostPort.Invoke.Run seed d ev site a b r ∧ b.mem = r.final.mem ∧
    Thread seed w fuel (pre ++ [ev]) (site+40) post returnIP y rest

theorem physical_calls (path : Thread seed w fuel [] start x returnIP y es) :
    HostedProof.Calls seed es (Appears seed w fuel start x y es) := by
  intro ev hit guest
  obtain ⟨pre,rest,eq⟩ := List.append_of_mem hit
  subst es
  obtain ⟨site,caller,a,_,b,post,before,act,body,after⟩ := path.at_event
  cases body with
  | reset cmd => have := cmd.command; unfold GuestCommand at guest; omega
  | print cmd => have := cmd.command; unfold GuestCommand at guest; omega
  | invoke _ ran limit checked =>
    exact ⟨_,ran.nested,checked,limit,pre,ev,rest,site,caller,a,b,post,_,rfl,rfl,before,act,
      ran,ran.memory,after⟩

structure Direct (seed : Bytes) (w : Window) (fuel : Nat) (x : State) (h : RAM)
    (s : St) (es : List Event) (tr : Trace) (y : State) : Prop where
  observed : Observed seed h (ports seed fuel) (regs w x) s es tr
  implemented : ∃ start, address seed 21 = some (imageBase+start) ∧
    Thread seed w fuel [] start x returnIP y es ∧
    Projection seed h (ports seed fuel) es tr (Appears seed w fuel start x y es)
  result : HostPort.Returned w x s y

theorem Direct.receipts (d : Direct seed w fuel x h s es tr y) (ok : flag w y = 1) :
    HostedProof.Receipts h (ports seed fuel) (HostPort.view w y).mem :=
  returned_receipts d.observed.done d.result ok

/-- No initial guest bank, oracle, service actions or predicted verdict
are arguments. The check on the instruction budget is decidable. -/
theorem execute_direct (ok : LinuxSeed.verify seed = true) (src : From true files p)
    (a : Prepared p snap dirty h) (tests : audit seed fuel h = true) (stack : Stack w)
    (deep : Deep w 131072) (entry : HostPort.Entry w x) (ram : HostPort.Mapped w x.mem h) :
    ∃ s es tr y, Direct seed w fuel x h s es tr y := by
  obtain ⟨s,es,v⟩ := visit a (ports seed fuel) (regs w x)
  have fit : HostPort.Fits (n := 22) ⟨regs w x,h⟩ :=
    ⟨(HostPort.view_fits w x (n := 22) (by decide)).regs,ram.bounded⟩
  have replies := v.recorded ok fit tests
  have issued := v.done.ordered.contract replies
  have provider := v.provide ok src a.input fit tests stack deep
  obtain ⟨i,y,addr,path,ret⟩ := HostPort.verified_realized ok (by decide : 20 ≤ 21)
    (HostedProof.verified_code ok) stack entry ram v.path issued provider
  let fallback : Invocation := ⟨w.toWindow,x,0,0,x⟩
  obtain ⟨t,pr⟩ := v.done.project fallback (physical_calls path)
  have clean : Projection seed h (ports seed fuel) es t (Clean seed) :=
    pr.weaken fun _ _ valid => valid.1
  exact ⟨s,es,t,y,⟨v,replies,issued,clean,clean.monitored v.done⟩,⟨i,addr,path,pr⟩,ret⟩

theorem Frame.execute_budget (initial : Frame w x dirty) (deep : Deep w 131072)
    (ok : LinuxSeed.verify seed = true) (src : From true files p) (a : Prepared p snap dirty h)
    (fits : Fits snap) (tests : audit seed fuel h = true) :
    ∃ s es tr y, Native seed w x dirty p snap h (ports seed fuel) s es tr y ∧
      Direct seed w fuel (stage w x p snap) h s es tr y := by
  have loaded := staged a fits initial.entry initial.mapped
  obtain ⟨s,es,tr,y,run⟩ := execute_direct ok src a tests initial.stack deep loaded.toEntry loaded.ram
  obtain ⟨i,addr,path,_⟩ := run.implemented
  exact ⟨s,es,tr,y,⟨initial,a,loaded,run.observed,⟨i,addr,path.steps⟩,run.result⟩,run⟩

open SimdGuest.Host.Witness (window)

theorem execute_budget (ok : LinuxSeed.verify seed = true) (src : From true files p)
    (fits : Fits snap) (bounded : HostPort.Bounded dirty) (a : Prepared p snap dirty h)
    (tests : audit seed fuel h = true) :
    ∃ x s es tr y, Native seed window x dirty p snap h (ports seed fuel) s es tr y ∧
      Direct seed window fuel (stage window x p snap) h s es tr y := by
  obtain ⟨x,initial⟩ := representable.mpr bounded
  exact ⟨x,initial.execute_budget (HostPort.Witness.deep (Nat.le_refl _)) ok src a fits tests⟩

end FormLang.Stage2.ProofGate.Port
