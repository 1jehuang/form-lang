import FormLang.Stage2.HostPortReset
import FormLang.Stage2.HostPortRawAgreement

/-! A reset at a specified occurrence of an already reached host action.
A raw failure reaches `bad` instead of the continuation. Only the return
branch is paired with the host reply. No scratch-register equality is
asserted, and the prefix and suffix use the original event history. -/
namespace FormLang.Stage2.HostPort
open Artifact (Bytes)
open LinuxExec (State)
open LinuxSeed (verify)

variable {bs : Bytes} {w : Window} {ev : Event} {ip exit : Nat}
  {caller x y post : State} {service : Service} {history : List Event}

theorem CheckedIO.Endpoint.agrees {pc : Nat} {v : State}
    (h : CheckedIO.Endpoint bs w ev ip x pc v)
    (act : Action bs w service history ev ip caller x exit y post)
    (ok : verify bs = true) (stack : Stack w) :
    Raw.Agrees w v y ∧ Raw.Agrees w (HostPort.pop v) post := by
  have same := Raw.agree h.effect act.effect
  rw [Raw.post_eq act ok stack]
  exact ⟨same,same.pop⟩

namespace Reset

structure Matched (bs : Bytes) (w : Window) (ev : Event) (ip : Nat)
    (x y post reply : State) : Prop extends Returned bs w ev ip x reply where
  exit : Raw.Agrees w (finish x reply) y
  resumed : Raw.Agrees w (pop (finish x reply)) post

structure Observed (bs : Bytes) (w : Window) (ev : Event) (ip : Nat) (x y post : State) : Prop where
  watched : ∀ reply, Watch w x reply →
    (reply.reg .rax = 0 ∧ Matched bs w ev ip x y post reply) ∨
    (reply.reg .rax ≠ 0 ∧ Refused bs w x reply)
  possible : ∃ reply, Watch w x reply ∧ Matched bs w ev ip x y post reply

end Reset

theorem Landing.reset_exit (land : Landing bs ev exit) (cmd : ev.command = 1) : exit = 0x2c8 := by
  cases land with
  | invoke _ e => have valid : 7 ≤ ev.command := e.valid.1; omega
  | _ => omega

theorem Action.reset (act : Action bs w service history ev ip caller x exit y post)
    (ok : verify bs = true) (stack : Stack w) (cmd : HostedProof.Reset ev) :
    exit = 0x2c8 ∧ Reset.Observed bs w ev ip x y post := by
  have matched {reply} (ret : Reset.Returned bs w ev ip x reply) :
      Reset.Matched bs w ev ip x y post reply := by
    obtain ⟨a,b⟩ := ret.endpoint.agrees act ok stack
    exact ⟨ret,a,b⟩
  obtain ⟨reply,os,ret⟩ := act.request.reset_possible ok stack cmd
  refine ⟨act.landing.reset_exit cmd.command,?_,reply,os,matched ret⟩
  intro r watch
  exact (act.request.reset ok stack cmd watch).imp_left (fun good => ⟨good.1,matched good.2⟩)

theorem Steps.reset {pc dst : Nat} {start last : State} {pre rest : List Event}
    (path : Steps bs w service history pc start dst last (pre ++ ev :: rest))
    (ok : verify bs = true) (stack : Stack w) (cmd : HostedProof.Reset ev) :
    ∃ ip caller x y post,
      Steps bs w service history pc start (ip+31) caller pre ∧
      Action bs w service (history ++ pre) ev ip caller x 0x2c8 y post ∧
      Reset.Observed bs w ev ip x y post ∧
      Steps bs w service ((history ++ pre) ++ [ev]) (ip+40) post dst last rest := by
  obtain ⟨ip,caller,x,exit,y,post,head,act,tail⟩ := path.at_event
  obtain ⟨rfl,observed⟩ := act.reset ok stack cmd
  exact ⟨ip,caller,x,y,post,head,act,observed,tail⟩

end FormLang.Stage2.HostPort
