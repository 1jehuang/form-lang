import FormLang.Stage2.ProofBudgetNative

/-!
# Reached instruction counts on the actual proof thread

`invoke` uses a sparse staging window, not the translation of the running
caller. Relocate the *given* fresh nested execution and use uniqueness at
the private return to compare the counts. This measures guest instructions
only, not the dispatcher, caller, OS, or clock cycles.

The correspondence is conditional on the returning `Direct` path, verified
seed bytes and successful audit of the same input at the same fuel. The
LinuxExec assumptions on code, translation, ordinary RAM and uninterrupted
execution are unchanged. No positive parser or checker verdict is required.
-/
namespace FormLang.Stage2.ProofDriver.Budget
open Artifact (Bytes)
open LinuxExec (view)
open LinuxExec.Staging (window)
open HostedProof (Event GuestCommand Guest Nested Dispatch Ordered Clean)

variable {seed : Bytes} {fuel cmd : Nat} {h m : RAM} {r b : Invocation}
  {es : List Event} {e : Event}

/-- Neither the physical count nor the physical monitor verdict is assumed
to fit the audit. The actual guest input supplies its own word bounds. -/
theorem invoke_count (ok : LinuxSeed.verify seed = true) (guest : GuestCommand e)
    (call : Nested seed e r) (blank : HostPort.Invoke.Fresh r) (input : Guest e.before m)
    (eval : invoke seed fuel e.command m = some b) : r.count = b.count := by
  have canon := (invoke_iff ok).mp eval
  obtain ⟨_,_,_,pc,_,_,addr,g,_⟩ := LinuxExec.verified_execute ok
    (Nat.le_trans (by decide : 7 ≤ 10) guest.1) (Nat.lt_of_le_of_lt guest.2 (by decide))
  have atPC : pc = r.start := Nat.add_left_cancel (Option.some.inj (addr.symm.trans call.slot))
  subst pc
  have regs (i) (hi : i ≤ 26) : (view window (start m)).regs i =
      (view r.window r.initial).regs i := (fresh m i hi).trans (blank i hi).symm
  have same : Same (view window (start m)).mem (view r.window r.initial).mem := by
    intro i hi
    rw [word _ hi,← input i hi,call.input i hi]
    exact Nat.mod_eq_of_lt (r.window.word_lt (.ram hi) r.initial.mem)
  obtain ⟨_,path,_⟩ := HostPort.Replay.relocate ok g call.entry (entry m) regs same call.steps
  have eq : b.start = r.start := Nat.add_left_cancel (Option.some.inj (canon.slot.symm.trans call.slot))
  have steps := canon.steps
  rw [canon.bank,canon.input,eq] at steps
  obtain ⟨_,_,file⟩ := LinuxSeed.verify_iff.mp ok
  exact (path.boundary_unique file (.inl rfl) steps (.inl rfl)).2.2

/-- A reached parser or an unskipped checker, including rejecting calls. -/
def Slot (seed : Bytes) (fuel : Nat) (h : RAM) (cmd : Nat) (m : RAM) : Prop :=
  ∃ j ∈ (run h (ports seed fuel)).seen,
    (cmd = parser j.kind ∧ m = parserInput h j) ∨
    (precheck h (ports seed fuel) j = 0 ∧ cmd = parser j.kind + 1 ∧
      m = restore h (frame h (ports seed fuel) j))

theorem Slot.audited (slot : Slot seed fuel h cmd m) (tests : audit seed fuel h = true) :
    ∃ b, invoke seed fuel cmd m = some b ∧ Clean seed cmd b := by
  refine clear_iff.mp ?_
  obtain ⟨j,hit,which⟩ := slot
  have both := Bool.and_eq_true_iff.mp (List.all_eq_true.mp tests _ hit)
  rcases which with ⟨rfl,rfl⟩ | ⟨allowed,rfl,rfl⟩
  · exact both.1
  simpa only [allowed,bne_self_eq_false,Bool.false_or] using both.2

theorem Slot.dispatched (slot : Slot seed fuel h cmd m)
    (ord : Ordered h (ports seed fuel) (h 12000) (run h (ports seed fuel)).seen es) :
    ∃ e ∈ es, GuestCommand e ∧ ∃ j ∈ (run h (ports seed fuel)).seen,
      Dispatch cmd m (ports seed fuel j cmd m) e := by
  obtain ⟨j,hit,which⟩ := slot
  have bounds := ord.kinds hit
  rcases which with ⟨rfl,rfl⟩ | ⟨allowed,rfl,rfl⟩
  · obtain ⟨ev,mem,obs⟩ := ord.parse hit
    exact ⟨ev,mem,by rw [GuestCommand,obs.command,parser]; omega,j,hit,obs⟩
  obtain ⟨ev,mem,obs⟩ := ord.check hit allowed
  exact ⟨ev,mem,by rw [GuestCommand,obs.command,parser]; omega,j,hit,obs⟩

theorem slot_of_event
    (ord : Ordered h (ports seed fuel) (h 12000) (run h (ports seed fuel)).seen es)
    (hit : e ∈ es) (guest : GuestCommand e) :
    ∃ m, Slot seed fuel h e.command m ∧ ∃ j ∈ (run h (ports seed fuel)).seen,
      Dispatch e.command m (ports seed fuel j e.command m) e := by
  obtain ⟨j,mem,which⟩ := ord.dispatch hit guest
  rcases which with obs | ⟨allowed,obs⟩
  · rw [obs.command]
    exact ⟨parserInput h j,⟨j,mem,.inl ⟨rfl,rfl⟩⟩,j,mem,obs⟩
  rw [obs.command]
  exact ⟨restore h (frame h (ports seed fuel) j),⟨j,mem,.inr ⟨allowed,rfl,rfl⟩⟩,j,mem,obs⟩

end FormLang.Stage2.ProofDriver.Budget

namespace FormLang.Stage2.ProofGate.Port
open Artifact (Bytes)
open LinuxExec (State returnIP)
open LinuxSeed (address imageBase)
open HostPort (Window Deep Action)
open HostedProof (St Event GuestCommand Guest Nested Clean Dispatch)
open ProofDriver (RAM Invocation Trace)
open ProofDriver.Budget (Slot audit ports invoke invoke_count slot_of_event)

variable {seed : Bytes} {w : Window} {fuel cmd : Nat} {x y : State} {h m : RAM}
  {s : St} {es pre rest : List Event} {tr : Trace} {e : Event} {r b : Invocation}

/-- The prefix fixes the occurrence even when the same event repeats.
The actual service uses the post-CALL state of this action and returns
to the continuation of this action. No budget comparison is part of the
central `Run` witness. -/
def PhysicalAt (seed : Bytes) (w : Window) (fuel : Nat) (x y : State)
    (pre : List Event) (e : Event) (rest : List Event) (r : Invocation) : Prop :=
  ∃ start site caller a b post, ∃ d : Deep w 248,
    address seed 21 = some (imageBase+start) ∧
    Thread seed w fuel [] start x (site+31) caller pre ∧
    Action seed w (service seed) pre e site caller a 0x348 b post ∧
    HostPort.Invoke.Run seed d e site a b r ∧ b.mem = r.final.mem ∧
    Thread seed w fuel (pre ++ [e]) (site+40) post returnIP y rest

structure Physical (seed : Bytes) (w : Window) (fuel : Nat) (x y : State)
    (es : List Event) (e : Event) (r : Invocation) : Prop where
  guest : GuestCommand e
  occurrence : ∃ pre rest, es = pre ++ e :: rest ∧ PhysicalAt seed w fuel x y pre e rest r

theorem Direct.physical_at (direct : Direct seed w fuel x h s es tr y)
    (pos : es = pre ++ e :: rest) (guest : GuestCommand e) :
    ∃ r, PhysicalAt seed w fuel x y pre e rest r ∧ r.count ≤ fuel ∧ Clean seed e.command r := by
  obtain ⟨start,addr,path,_⟩ := direct.implemented
  rw [pos] at path
  obtain ⟨site,caller,a,_,b,post,before,act,body,after⟩ := path.at_event
  cases body with
  | reset cmd => have := cmd.command; unfold GuestCommand at guest; omega
  | print cmd => have := cmd.command; unfold GuestCommand at guest; omega
  | invoke _ ran limit checked =>
    exact ⟨_,⟨start,site,caller,a,b,post,_,addr,before,act,ran,ran.memory,after⟩,limit,checked⟩

theorem Direct.physical (direct : Direct seed w fuel x h s es tr y)
    (hit : e ∈ es) (guest : GuestCommand e) : ∃ r, Physical seed w fuel x y es e r := by
  obtain ⟨l,t,pos⟩ := List.append_of_mem hit
  obtain ⟨v,ran,_⟩ := direct.physical_at pos guest
  exact ⟨v,guest,l,t,pos,ran⟩

theorem Physical.mem (call : Physical seed w fuel x y es e r) : e ∈ es := by
  obtain ⟨_,_,pos,_⟩ := call.occurrence
  rw [pos]
  exact List.mem_append_right _ (.head _)

theorem Physical.nested (call : Physical seed w fuel x y es e r) :
    Nested seed e r ∧ HostPort.Invoke.Fresh r := by
  obtain ⟨_,_,_,here⟩ := call.occurrence
  obtain ⟨_,_,_,_,_,_,_,_,_,_,ran,_⟩ := here
  exact ⟨ran.nested,ran.fresh⟩

/-- Any successful canonical evaluation at the event's full input has
the very same count, not merely an upper bound on the physical guest. -/
theorem Physical.count_eq (call : Physical seed w fuel x y es e r)
    (ok : LinuxSeed.verify seed = true) (input : Guest e.before m)
    (eval : invoke seed fuel e.command m = some b) : r.count = b.count :=
  invoke_count ok call.guest call.nested.1 call.nested.2 input eval

/-- The ordered request and the *canonical* return describe the same
event as the physical run, including the entire overlaid guest response. -/
theorem Physical.at_slot (call : Physical seed w fuel x y es e r)
    (ok : LinuxSeed.verify seed = true) (tests : audit seed fuel h = true)
    (slot : Slot seed fuel h cmd m) {j : ProofJobs.Job}
    (obs : Dispatch cmd m (ports seed fuel j cmd m) e) :
    ∃ b, Dispatch cmd m (LinuxExec.view b.window b.final).mem e ∧
      invoke seed fuel cmd m = some b ∧ r.count = b.count := by
  obtain ⟨u,eval,_⟩ := slot.audited tests
  refine ⟨u,?_,eval,call.count_eq ok obs.input (by rwa [obs.command])⟩
  rw [ports,eval] at obs
  exact obs

/-- Every required canonical slot occurs in the given physical execution. -/
theorem Direct.slot_call (direct : Direct seed w fuel x h s es tr y)
    (ok : LinuxSeed.verify seed = true) (tests : audit seed fuel h = true)
    (slot : Slot seed fuel h cmd m) :
    ∃ e r b, Physical seed w fuel x y es e r ∧ e.command = cmd ∧ Guest e.before m ∧
      invoke seed fuel cmd m = some b ∧ r.count = b.count := by
  obtain ⟨ev,hit,guest,_,_,obs⟩ := slot.dispatched direct.observed.done.ordered
  obtain ⟨v,call⟩ := direct.physical hit guest
  obtain ⟨u,_,eval,count⟩ := call.at_slot ok tests slot obs
  exact ⟨ev,v,u,call,obs.command,obs.input,eval,count⟩

/-- Conversely, every actual guest, with its own input and count, is
accounted for by a reached canonical slot of this very walk. -/
theorem Direct.call_slot (direct : Direct seed w fuel x h s es tr y)
    (ok : LinuxSeed.verify seed = true) (tests : audit seed fuel h = true)
    (call : Physical seed w fuel x y es e r) :
    ∃ m b, Slot seed fuel h e.command m ∧ Guest e.before m ∧
      invoke seed fuel e.command m = some b ∧ r.count = b.count := by
  obtain ⟨g,slot,_,_,obs⟩ := slot_of_event direct.observed.done.ordered call.mem call.guest
  obtain ⟨u,_,eval,count⟩ := call.at_slot ok tests slot obs
  exact ⟨g,u,slot,obs.input,eval,count⟩

/-- At a specified position, not just some event with the same command. -/
theorem Direct.dispatched_at (direct : Direct seed w fuel x h s es tr y)
    (ok : LinuxSeed.verify seed = true) (tests : audit seed fuel h = true)
    (pos : es = pre ++ e :: rest) (guest : GuestCommand e) :
    ∃ r m b, PhysicalAt seed w fuel x y pre e rest r ∧ Slot seed fuel h e.command m ∧
      Dispatch e.command m (LinuxExec.view b.window b.final).mem e ∧
      invoke seed fuel e.command m = some b ∧ r.count = b.count := by
  obtain ⟨v,here,_⟩ := direct.physical_at pos guest
  have call : Physical seed w fuel x y es e v := ⟨guest,pre,rest,pos,here⟩
  obtain ⟨g,slot,_,_,obs⟩ := slot_of_event direct.observed.done.ordered call.mem guest
  obtain ⟨u,dispatch,eval,count⟩ := call.at_slot ok tests slot obs
  exact ⟨v,g,u,here,slot,dispatch,eval,count⟩

end FormLang.Stage2.ProofGate.Port
