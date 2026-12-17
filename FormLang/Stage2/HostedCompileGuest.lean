import FormLang.Stage2.HostedCompileRun
import FormLang.Stage2.HostPortGuestReplay
import FormLang.Stage2.HostPortRealized
import FormLang.Stage2.HostPortReset

/-!
# Reusable execution boundary for the no-port commands of compile.form

Each published reply has to be the guest RAM of a fresh, fetched execution.
Such a witness suffices to run that guest again on the actual caller's
window, at the same instruction count. This works for all no-port slots
7 to 19, not just the proof parsers and checkers.
-/
namespace FormLang.Stage2.HostedCompile
open Artifact (Bytes)
open LinuxExec (State Entry Steps view returnIP)
open LinuxSeed (address imageBase verify guestWords)
open ProofDriver (RAM Same Invocation)
open HostedProof (Nested Guest Dispatch)


variable {seed : Bytes} {e : Event} {slot : Nat} {input output : RAM} {r : Invocation}

structure Returned (seed : Bytes) (slot : Nat) (input output : RAM) : Prop where
  execution : ∃ r : Invocation, Entry r.window r.initial ∧ HostPort.Invoke.Fresh r ∧
    Same (view r.window r.initial).mem input ∧ address seed slot = some (imageBase+r.start) ∧
    Steps seed r.window.env r.start r.initial returnIP r.final r.count ∧
    Same output (view r.window r.final).mem

/-- Exactly the post-reset calls allowed in the guest part of slot 23. -/
inductive Local (seed : Bytes) (e : Event) : Prop where
  | reset (cmd : HostedProof.Reset e)
  | guest {r : Invocation} (lo : 7 ≤ e.command) (hi : e.command < 20)
      (keep : ∀ i, i < guestWords → e.after i = e.before i)
      (call : Nested seed e r) (fresh : HostPort.Invoke.Fresh r)

theorem Returned.served (h : Returned seed slot input output) (dispatch : Dispatch slot input output e)
    (lo : 7 ≤ slot := by decide) (hi : slot < 20 := by decide) : Local seed e := by
  obtain ⟨r,entry,fresh,initial,addr,steps,final⟩ := h.execution
  have same := HostPort.Invoke.Matches.of_dispatch (r := r) dispatch final
  obtain ⟨kept,upper⟩ := HostPort.Invoke.matches_iff.mp same
  exact .guest (by rwa [dispatch.command]) (by rwa [dispatch.command]) kept
    (r := r) ⟨entry,fun i small => (dispatch.input i small).trans (initial i small).symm,
      by rwa [dispatch.command],steps,upper⟩ fresh

theorem Local.bounded (h : Local seed e) (pre : HostPort.Bounded e.before) : HostPort.Bounded e.after := by
  intro i hi
  cases h with
  | reset cmd =>
    rw [cmd.after,HostedProof.overlay]; split
    · decide
    exact pre _ hi
  | @guest r _ _ frame nested =>
    by_cases lo : i < guestWords
    · rw [frame i lo]; exact pre _ hi
    unfold guestWords at lo
    obtain ⟨j,hj,rfl⟩ : ∃ j, j < 16777216 ∧ i = 16777216+j := ⟨i-16777216,by omega,by omega⟩
    rw [nested.output j hj]
    exact r.window.word_lt (.ram hj) _

theorem Local.command (h : Local seed e) : HostPort.Command e := by
  have cases : e.command = 1 ∨ (7 ≤ e.command ∧ e.command < 20) := by
    cases h with
    | reset cmd => exact .inl cmd.command
    | guest lo hi => exact .inr ⟨lo,hi⟩
  exact ⟨by omega,by omega,fun bad => False.elim (by omega)⟩

variable {w : HostPort.Window} {ip : Nat} {x : State} {es : List Event}

inductive Body (seed : Bytes) (w : HostPort.Window) (e : Event) (ip : Nat) (x : State) :
    Nat → State → Prop where
  | reset {reply} (cmd : HostedProof.Reset e) (watch : HostPort.Reset.Watch w x reply)
      (ran : HostPort.Reset.Returned seed w e ip x reply) :
      Body seed w e ip x 0x2c8 (HostPort.Reset.finish x reply)
  | guest {d : HostPort.Deep w 248} {r y} (low : 7 ≤ e.command) (high : e.command < 20)
      (ran : HostPort.Invoke.Run seed d e ip x y r) : Body seed w e ip x 0x348 y

theorem Local.realize (h : Local seed e) (ok : verify seed = true) (stack : HostPort.Stack w)
    (deep : HostPort.Deep w 248) (req : HostPort.Request seed w e ip x) :
    ∃ exit y, Body seed w e ip x exit y ∧ HostPort.CheckedIO.Endpoint seed w e ip x exit y := by
  cases h with
  | reset cmd =>
    obtain ⟨_,watch,ran⟩ := req.reset_possible ok stack cmd
    exact ⟨_,_,.reset cmd watch ran,ran.endpoint⟩
  | @guest r lo hi kept call fresh =>
    obtain ⟨start,a,entered⟩ := HostPort.Invoke.launch (x := x) ok deep (by rwa [req.rdx])
      (by rwa [req.rdx]) req.sp req.df
    have eq : start = r.start := Nat.add_left_cancel (Option.some.inj ((entered.slot req).symm.trans call.slot))
    subst start
    obtain ⟨b,steps,out,_⟩ := entered.replay req call fresh
    obtain ⟨_,ran⟩ := entered.at_event req stack steps (HostPort.Invoke.matches_iff.mpr ⟨kept,out⟩)
    exact ⟨_,_,.guest lo hi ran,ran.endpoint⟩

def Locals (seed : Bytes) (es : List Event) := ∀ e ∈ es, Local seed e

theorem Locals.replies (calls : Locals seed es) : HostPort.Replies es := fun _ hit => (calls _ hit).bounded

theorem Locals.contract (calls : Locals seed es) : HostPort.Contract (fun _ => Local seed) es := by
  refine ⟨?_,fun _ hit => (calls _ hit).command,calls.replies⟩
  suffices ∀ history, HostPort.Dialogue (fun _ => Local seed) history es from this []
  induction es with
  | nil => exact fun _ => .nil
  | cons x xs ih => exact fun _ => .cons (calls _ (.head _)) (ih (fun _ h => calls _ (.tail _ h)) _)

theorem Locals.provide (calls : Locals seed es) (ok : verify seed = true) (stack : HostPort.Stack w)
    (deep : HostPort.Deep w 248) : HostPort.Provides seed w (fun _ => Body seed w) [] es := by
  intro pre ev rest eq site u req
  exact (calls ev (eq.symm ▸ List.mem_append_right _ (.head _))).realize ok stack deep req

end FormLang.Stage2.HostedCompile
