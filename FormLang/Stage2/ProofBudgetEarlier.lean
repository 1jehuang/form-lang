import FormLang.Stage2.ProofBudgetFirst
import FormLang.Stage2.ProofBudgetPrefix
import FormLang.Stage2.HostPortIssue

/-!
# Physical calls before a failed audit

Bound and identify each earlier parser and unskipped checker by its
occurrence in one actual proof-driver thread. The command numbers may
repeat. Neither a full audit nor a returning proof driver is required.
-/
namespace FormLang.Stage2.ProofGate.Port
open Artifact (Bytes)
open LinuxExec (State Steps returnIP fetch tick)
open HostPort (Window Deep Request push Stack Mapped)
open HostPort.Invoke (Start invocation same_env)
open HostedProof (Event Guest GuestCommand)
open ProofDriver (Invocation RAM Same)
open ProofDriver.Budget (audit ports Return Problem reachedSlots)

variable {seed : Bytes} {w : Window} {d : Deep w 248} {e : Event} {m : RAM}
  {site target fuel n : Nat} {u entered z : State} {r : Invocation}
open ProofDriver.Budget (clear invoke invoke_count)
open HostedProof (St Clean Dispatch)
open LinuxSeed (address imageBase)
variable {pc dst : Nat} {x y : State} {regs0 : Registers} {a : St}
  {h dirty : RAM} {es pre rest : List Event} {p : ProofSource.Plan} {files : Files}
  {snap : TermQuote.Snapshot}

/-- Only the real prefix contributes to these indices. -/
structure Earlier (seed : Bytes) (w : Window) (fuel : Nat) (h : RAM)
    (pc : Nat) (x : State) (dst : Nat) (y : State) (pre : List Event) : Prop where
  path : Thread seed w fuel [] pc x dst y pre
  at_rank : ∀ i < (guestEvents pre).length,
    ∃ before e after site caller u v post, ∃ d : Deep w 248, ∃ r b m,
      pre = before ++ e :: after ∧ (guestEvents before).length = i ∧ GuestCommand e ∧
      Thread seed w fuel [] pc x (site+31) caller before ∧
      HostPort.Action seed w (service seed) before e site caller u 0x348 v post ∧
      HostPort.Invoke.Run seed d e site u v r ∧ v.mem = r.final.mem ∧
      Thread seed w fuel (before ++ [e]) (site+40) post dst y after ∧
      (reachedSlots seed fuel h)[i]? = some (e.command,m) ∧ invoke seed fuel e.command m = some b ∧
      Dispatch e.command m (LinuxExec.view b.window b.final).mem e ∧
      r.count = b.count ∧ r.count ≤ fuel ∧ Clean seed e.command r

theorem Earlier.of_rank (ok : LinuxSeed.verify seed = true)
    (run : Thread seed w fuel [] pc x dst y pre)
    (aligned : ∀ {i : Nat} {e}, (guestEvents pre)[i]? = some e → ∃ m b,
      (reachedSlots seed fuel h)[i]? = some (e.command,m) ∧ invoke seed fuel e.command m = some b ∧
      Dispatch e.command m (LinuxExec.view b.window b.final).mem e) : Earlier seed w fuel h pc x dst y pre := by
  refine ⟨run,?_⟩
  intro i lt
  have found := List.getElem?_eq_getElem (l := guestEvents pre) lt
  obtain ⟨before,after,pos,rank,guest⟩ := guestEvents_get_iff.mp found
  obtain ⟨m,b,atSlot,eval,dispatch⟩ := aligned found
  have request := dispatch.input
  rw [pos] at run
  obtain ⟨_,_,_,_,_,_,head,act,body,last⟩ := run.at_event
  cases body with
  | reset r => have := r.command; unfold GuestCommand at guest; omega
  | print r => have := r.command; unfold GuestCommand at guest; omega
  | invoke _ call bound monitor =>
    have count := invoke_count ok guest call.nested call.fresh request eval
    exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,pos,rank,guest,head,act,call,call.memory,last,atSlot,eval,
      dispatch,count,bound,monitor⟩

theorem Visit.earlier (v : Visit h (ports seed fuel) regs0 a es)
    (ok : LinuxSeed.verify seed = true) (part : List.IsPrefix pre es)
    (prior : ∀ i < (guestEvents pre).length, ∃ cmd g,
      (reachedSlots seed fuel h)[i]? = some (cmd,g) ∧ clear seed fuel cmd g = true)
    (run : Thread seed w fuel [] pc x dst y pre) : Earlier seed w fuel h pc x dst y pre := by
  apply Earlier.of_rank ok run
  intro i _ found
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp found
  obtain ⟨tail,rfl⟩ := part
  have same : guestEvents (pre ++ tail) = guestEvents pre ++ guestEvents tail := List.filter_append ..
  obtain ⟨_,m,atSlot,dispatch⟩ := v.guest_order.2
    (show (guestEvents (pre ++ tail))[i]? = _ by rw [same,List.getElem?_append_left lt]; exact found)
  obtain ⟨_,_,hit,passed⟩ := prior i lt
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (hit.symm.trans atSlot))
  obtain ⟨b,eval,_⟩ := ProofDriver.Budget.clear_iff.mp passed
  rw [ProofDriver.Budget.ports,eval] at dispatch
  exact ⟨_,_,atSlot,eval,dispatch⟩

/-- Lower on actual homes and launch from the real proof slot entry.
Width of logical outputs permits lowering the source trace, but no
implementation or delivery of the discarded suffix is inferred. -/
theorem Visit.issue_prefix (v : Visit h (ports seed fuel) (regs w x) a es)
    (ok : LinuxSeed.verify seed = true) (src : From true files p) (input : ProofDriver.Input h p.emit)
    (stack : Stack w) (deep : Deep w 131072) (entry : HostPort.Entry w x) (ram : Mapped w x.mem h)
    (pos : es = pre ++ e :: rest)
    (early : ∀ a ∈ pre, GuestCommand a → ∃ j g,
      Dispatch a.command g (ports seed fuel j a.command g) a ∧ clear seed fuel a.command g = true) :
    ∃ pc site caller, address seed 21 = some (imageBase+pc) ∧
      Thread seed w fuel [] pc x (site+31) caller pre ∧
      (∃ disp, HostPort.fetchCall seed (site+31) = some disp ∧
        HostPort.call w.env (site+31) caller disp = some (0x180,push w site caller)) ∧
      Request seed w e site (push w site caller) := by
  let init := {HostPort.view w x with mem := h}
  have rel : HostPort.Rel w x init x := ⟨entry,fun _ _ => rfl,ram,fun _ _ => rfl,fun _ _ => rfl⟩
  have fit : HostPort.Fits (n := 22) ⟨regs w x,h⟩ := rel.fits (by decide : 22 ≤ 26)
  obtain ⟨fragment,provider,width⟩ := v.prefix_provide ok src input fit stack deep ⟨e :: rest,pos.symm⟩ early
  obtain ⟨admitted,installed⟩ := HostedProof.verified_code ok
  obtain ⟨pc,image⟩ := HostPort.installed ok (by decide : 20 ≤ 21) installed
  obtain ⟨_,trace,_⟩ := v.path.lower (s := init) admitted.lowered fit width
  rw [pos] at trace
  obtain ⟨ip,_,caller,body,_,_,req,call,_⟩ := (image.issue stack trace rel fragment provider).call
  exact ⟨pc,LinuxExec.place pc ip,caller,image.address,body,call,req⟩

end FormLang.Stage2.ProofGate.Port
