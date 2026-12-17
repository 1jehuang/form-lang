import FormLang.Stage2.HostPortGuest
import FormLang.Stage2.HostPortGuestParser

/-!
# Replay a reached guest observation at the real dispatcher

The witness may use an unrelated admissible LinuxExec window. Its only
extra input constraint is the cleared register bank established by the
launcher's REP. Its guest RAM, entry address and return come from `Nested`.
The second run is constructed, not supplied. Its new window, actual CALL,
return memory, monitor and fetched epilogue belong to this request.

The RX and ordinary-RAM assumptions are those of LinuxExec. In particular
translations remain stable, with the host CALL word and 248 more private
bytes supplied by `Stack` and `Deep`. No interrupt, fault, MMIO or kernel
transition is modeled inside a returning guest. A guest return remains
necessary. The theorem does not assert that all parser inputs terminate.
-/
namespace FormLang.Stage2.HostPort
open Artifact (Bytes)
open LinuxExec (State returnIP)
open LinuxSeed (verify guestWords)
open ProofDriver (Invocation Same)
open HostedProof (GuestCommand Nested Clean)

variable {bs : Bytes} {w : Window} {x a y caller post : State} {d : Deep w 248}
  {ev : Event} {r : Invocation} {ip exit : Nat} {history : List Event} {service : Service}

namespace Invoke

/-- Only the old observation must supply this. At the physical service
call the 27 stores in `Start` prove it. -/
def Fresh (r : Invocation) : Prop :=
  ∀ i, i ≤ 26 → (LinuxExec.view r.window r.initial).regs i = 0

theorem Run.fresh (run : Run bs d ev ip x y r) : Fresh r := by
  unfold Fresh
  rw [run.window]
  exact run.launched.fresh

/-- Only the upper guest extent is used here. No preserved caller words
or response bounds are needed to construct the real guest execution. -/
theorem Start.replay (h : Start bs d x r.start a) (req : Request bs w ev ip x)
    (call : Nested bs ev r) (fresh : Fresh r) :
    ∃ b, LinuxExec.Steps bs w.env r.start a returnIP b r.count ∧
      HostedProof.Guest ev.after (LinuxExec.view d.window b).mem ∧
      (Clean bs ev.command r ↔ Clean bs ev.command (invocation d r.start a r.count b)) := by
  obtain ⟨_,g⟩ := h.guest
  have regs (i) (hi : i ≤ 26) :
      (LinuxExec.view d.window a).regs i = (LinuxExec.view r.window r.initial).regs i :=
    (h.fresh i hi).trans (fresh i hi).symm
  have input : Same (LinuxExec.view d.window a).mem (LinuxExec.view r.window r.initial).mem :=
    fun i hi => (h.input req i hi).symm.trans (call.input i hi)
  obtain ⟨b,back,out,check⟩ := Replay.relocate h.verified g call.entry h.toEntry regs input call.steps
  refine ⟨b,?_,fun i hi => (call.output i hi).trans (out i hi).symm,?_⟩
  · rw [← same_env d]; exact back
  unfold Clean HostedProof.clear
  by_cases term : ev.command = 10
  · rw [ite_eq_left term,ite_eq_left term]
    exact Replay.parser h.verified (term ▸ call.slot) call.entry h.toEntry regs input call.steps back
  rw [ite_eq_right term,ite_eq_right term]
  by_cases tested : ev.command = 11 ∨ ev.command = 12 ∨ ev.command = 14
  · rw [ite_eq_left tested,ite_eq_left tested]
    obtain ⟨_,_,_,rev⟩ := Replay.relocate h.verified g h.toEntry call.entry
      (fun i hi => (regs i hi).symm) (fun i hi => (input i hi).symm) back
    exact ⟨check,rev⟩
  rw [ite_eq_right tested,ite_eq_right tested]

end Invoke

/-- Same number of guest instructions and the same monitor verdict,
including when the monitored invocation failed its arithmetic test. -/
theorem Request.replay_exact (req : Request bs w ev ip x) (ok : verify bs = true)
    (stack : Stack w) (d : Deep w 248) (cmd : GuestCommand ev)
    (kept : ∀ i, i < guestWords → ev.after i = ev.before i)
    (call : Nested bs ev r) (fresh : Invoke.Fresh r) :
    ∃ y s, Invoke.Run bs d ev ip x y s ∧ s.count = r.count ∧
      (Clean bs ev.command r ↔ Clean bs ev.command s) := by
  obtain ⟨start,a,h⟩ := req.guest_start ok d cmd
  have eq : start = r.start := Nat.add_left_cancel (Option.some.inj ((h.slot req).symm.trans call.slot))
  subst start
  obtain ⟨b,back,out,check⟩ := h.replay req call fresh
  have same : Invoke.Matches ev (Invoke.invocation d r.start a r.count b) :=
    Invoke.matches_iff.mpr ⟨kept,out⟩
  obtain ⟨y,run⟩ := h.at_event req stack back same
  exact ⟨y,_,run,rfl,check⟩

/-- Exact residual boundary for a fixed event and observed count. A
return on the caller's own translation supplies the fresh witness in the
reverse projection. No independent witness of that physical run is needed
in the construction, including for a failing arithmetic monitor. -/
theorem Request.replay_iff (req : Request bs w ev ip x) (ok : verify bs = true)
    (stack : Stack w) (d : Deep w 248) (cmd : GuestCommand ev) (n : Nat) (verdict : Bool) :
    (∃ y s, Invoke.Run bs d ev ip x y s ∧ s.count = n ∧ HostedProof.clear bs ev.command s = verdict) ↔
    (∀ i, i < guestWords → ev.after i = ev.before i) ∧
      ∃ r, Nested bs ev r ∧ Invoke.Fresh r ∧ r.count = n ∧ HostedProof.clear bs ev.command r = verdict := by
  constructor
  · rintro ⟨_,s,run,count,test⟩
    exact ⟨(Invoke.matches_iff.mp run.matches).1,s,run.nested,run.fresh,count,test⟩
  · rintro ⟨kept,r,call,fresh,count,test⟩
    obtain ⟨y,s,run,steps,check⟩ := req.replay_exact ok stack d cmd kept call fresh
    exact ⟨y,s,run,steps.trans count,(Bool.eq_iff_iff.mpr check.symm).trans test⟩

/-- The endpoint for composing with the caller from this post-CALL state.
The new `Nested` is `run.nested`, and `run.memory` identifies every
physical byte at the service RET with the actual guest's return memory. -/
theorem Request.replay (req : Request bs w ev ip x) (ok : verify bs = true)
    (stack : Stack w) (d : Deep w 248) (cmd : GuestCommand ev)
    (kept : ∀ i, i < guestWords → ev.after i = ev.before i)
    (call : Nested bs ev r) (fresh : Invoke.Fresh r) :
    ∃ y s, Invoke.Run bs d ev ip x y s ∧ s.count = r.count ∧
      (Clean bs ev.command r → Clean bs ev.command s) := by
  obtain ⟨y,s,run,count,check⟩ := req.replay_exact ok stack d cmd kept call fresh
  exact ⟨y,s,run,count,check.mp⟩

/-- For a trace already recorded, only the private bytes, dead registers
and scratch flags are allowed to differ at the original continuation. -/
theorem Action.replay (act : Action bs w service history ev ip caller x exit y post)
    (ok : verify bs = true) (stack : Stack w) (d : Deep w 248) (cmd : GuestCommand ev)
    (kept : ∀ i, i < guestWords → ev.after i = ev.before i)
    (call : Nested bs ev r) (fresh : Invoke.Fresh r) :
    exit = 0x348 ∧ ∃ z s, Invoke.Matched bs d ev ip x y post z s ∧ s.count = r.count ∧
      (Clean bs ev.command r → Clean bs ev.command s) := by
  obtain ⟨z,s,run,count,check⟩ := act.request.replay ok stack d cmd kept call fresh
  have agree := Raw.agree run.endpoint.effect act.effect
  exact ⟨act.landing.guest cmd,z,s,⟨run,agree,by rw [Raw.post_eq act ok stack]; exact agree.pop⟩,
    count,check⟩

end FormLang.Stage2.HostPort
