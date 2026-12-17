import FormLang.Stage2.HostedDriverFailure
import FormLang.Stage2.HostedDriverLogNative
import FormLang.Stage2.HostPortStderr

/-!
# One implementation for the returning normal driver

The four cases use the actual command, post-CALL bytes and pre-RET state.
The compiler and publisher share the driver window and use fresh nested
frames. Reporting uses the checked stdout or stderr branch as appropriate.
-/
namespace FormLang.Stage2.HostedDriver
open Artifact (Bytes)
open HostPath (Parts)
open HostPort (Bounded Fits)
open ProofGate (From Files)
open HostedCompile (Finished PendingAudit Transaction FileCall FileRun Invoked)
open HostedCompile.Resolve (DriverWord)
open HostedFile (ReadReplies WriteReplies)
open Entry (header Ready)

variable {j : Build} {x s t : St} {k : Transfer} {z : HostedCompile.St} {f : HostedFile.St}
  {es fs gs pre : List Event} {ev : Event} {snap : TermQuote.Snapshot} {file : Bytes}

open HostPort (Window Deep Stack Request Realized Action)
open HostPort.Nested (Isolated)
open HostPort.Log (text)
open LinuxExec (State returnIP)

variable {w : Window} {d : Deep w 256} {ip exit start : Nat} {a b y u v caller post : State}

/-- Two more host frames (compiler and proof driver), then the deepest
reset, guest or output operation. The driver itself is already entered. -/
abbrev depth := 256 + (256 + 131072)

inductive Allowed (k : Transfer) : Event → Prop where
  | compiler : Allowed k k.compile
  | file : k.result 75 = 0 → Allowed k k.publish
  | stdout {ev : Event} : Reporting.Allowed ev → Allowed k ev
  | stderr {ev : Event} : ev.command = 3 → HostPort.Print.Packet (ev.before 9996) (text ev) ev →
      HostPort.Print.Bounds (ev.before 9996) (text ev) → Allowed k ev

theorem Allowed.command (h : Allowed k ev) : HostPort.Command ev := by
  cases h with
  | compiler => simp [HostPort.Command,Transfer.compile,compileEvent]
  | file => simp [HostPort.Command,Transfer.publish,publishEvent]
  | stdout p => simp [HostPort.Command,p.print.command]
  | stderr cmd => simp [HostPort.Command,cmd]

inductive Body (j : Build) (k : Transfer) (w : Window) (ev : Event) (ip : Nat) (a : State) :
    Nat → State → Prop where
  | compiler {d : Deep w 256} {v : State} : ev = k.compile →
      Invoked j.seed j.fuel j.input j.world d ev ip a v k.calls k.compiler → Body j k w ev ip a 0x348 v
  | file {d : Deep w 256} {v : State} : ev = k.publish → k.result 75 = 0 →
      FileRun j.seed d ev ip a v j.rd j.wr k.output k.packets → Body j k w ev ip a 0x348 v
  | stdout {v : State} : ev.command = 2 → HostPort.Log.Service j.seed w ev ip a (text ev) v →
      Body j k w ev ip a 0x2a8 v
  | stderr {v : State} : ev.command = 3 → HostPort.Stderr.Service j.seed w ev ip a (text ev) v →
      Body j k w ev ip a 0x2a8 v

abbrev service (k : Transfer) : HostPort.Service := fun _ => Allowed k
abbrev implementation (j : Build) (k : Transfer) (w : Window) : HostPort.Implementation :=
  fun _ => Body j k w
abbrev Thread (j : Build) (k : Transfer) (w : Window) :=
  Realized j.seed w (service k) (implementation j k w)

/-- The part of a returning compiler invocation required to dispatch the
actual driver. Neither a successful load nor a source plan is necessary. -/
structure Returning (j : Build) (k : Transfer) : Prop where
  path : HostedCompile.Run HostedCompile.B.entry (requestState k.caller) HostedCompile.B.halt
    k.compiler k.calls
  services : HostedCompile.Services j.seed j.fuel j.input j.world k.calls
  issue : k.result 75 = 0 → FileCall k.publish j.rd j.wr k.output k.packets

theorem HandOff.returning (h : HandOff j x k) : Returning j k :=
  ⟨h.compiled.path,h.compiled.services,h.issue⟩

theorem Returning.realize (h : Returning j k) (ok : LinuxSeed.verify j.seed = true) (stack : Stack w) (deep : Deep w depth)
    (iso : Isolated w) (valid : Allowed k ev) (req : Request j.seed w ev ip a) :
    ∃ exit v, Body j k w ev ip a exit v ∧ HostPort.CheckedIO.Endpoint j.seed w ev ip a exit v := by
  have frame : Deep w 256 := deep.shorten (by decide)
  cases valid with
  | compiler =>
    obtain ⟨_,run⟩ := h.services.invoke (call := k.compile) (z := k.compiler) h.path rfl rfl req ok stack deep iso frame
    exact ⟨_,_,.compiler rfl run,run.endpoint⟩
  | file yes =>
    obtain ⟨_,run⟩ := (h.issue yes).nested req ok stack frame iso
    exact ⟨_,_,.file rfl yes run,run.endpoint⟩
  | stdout p =>
    obtain ⟨_,run⟩ := req.log_possible ok stack p.print p.bounds
      (deep.shorten (Nat.le_trans p.short (by decide)))
    exact ⟨_,_,.stdout p.print.command run,run.endpoint⟩
  | stderr cmd packet bounds =>
    obtain ⟨_,run⟩ := req.stderr_possible ok stack cmd packet bounds
      (deep.shorten (Nat.le_trans bounds.cap (by decide)))
    exact ⟨_,_,.stderr cmd run,run.endpoint⟩

theorem Allowed.contract (calls : ∀ e ∈ es, Allowed k e) (replies : HostPort.Replies es) :
    HostPort.Contract (service k) es := by
  refine ⟨?_,fun _ hit => (calls _ hit).command,replies⟩
  suffices ∀ logs, (∀ e ∈ logs, Allowed k e) → ∀ hist, HostPort.Dialogue (service k) hist logs from
    this _ calls []
  intro logs
  induction logs with
  | nil => exact fun _ _ => .nil
  | cons e tail ih => exact fun yes _ => .cons (yes _ (.head _)) (ih (fun _ m => yes _ (.tail _ m)) _)

theorem Returning.provide (h : Returning j k) (ok : LinuxSeed.verify j.seed = true) (stack : Stack w) (deep : Deep w depth)
    (iso : Isolated w) (calls : ∀ e ∈ es, Allowed k e) :
    HostPort.Provides j.seed w (implementation j k w) [] es := by
  intro pre ev rest eq ip a req
  have allowed := calls ev (eq.symm ▸ List.mem_append_right _ (.head _))
  exact h.realize ok stack deep iso allowed req

theorem HandOff.realize (h : HandOff j x k) (o : Origin j) (stack : Stack w) (deep : Deep w depth)
    (iso : Isolated w) (valid : Allowed k ev) (req : Request j.seed w ev ip a) :
    ∃ exit v, Body j k w ev ip a exit v ∧ HostPort.CheckedIO.Endpoint j.seed w ev ip a exit v :=
  h.returning.realize o.verified stack deep iso valid req

namespace Conclusion
variable (h : Conclusion j x k t es) (blame : Blame k)
include h blame

theorem allowed : ∀ ev ∈ k.issued ++ es, Allowed k ev := by
  intro ev hit
  rcases List.mem_append.mp hit with head | log
  · rw [Transfer.issued,events] at head
    split at head
    · rename_i yes
      rcases List.mem_cons.mp head with rfl | tail
      · exact .compiler
      cases List.mem_singleton.mp tail
      exact .file yes
    cases List.mem_singleton.mp head
    exact .compiler
  by_cases pass : k.Passed
  · obtain ⟨ran,ready⟩ := h.success pass
    exact .stdout (ran.print ready log)
  have p := (h.failure pass).printReady (h.hand.stderr pass blame)
  exact .stderr (p.command ev log) (p.packet ev log) (p.bounds ev log)

theorem contract : HostPort.Contract (service k) (k.issued ++ es) :=
  Allowed.contract (h.allowed blame) h.replies

theorem provide (o : Origin j) (stack : Stack w) (deep : Deep w depth) (iso : Isolated w) :
    HostPort.Provides j.seed w (implementation j k w) [] (k.issued ++ es) :=
  h.hand.returning.provide o.verified stack deep iso (h.allowed blame)

end Conclusion

end FormLang.Stage2.HostedDriver
