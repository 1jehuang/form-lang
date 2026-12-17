import FormLang.Stage2.HostPortGuestEndpoint
import FormLang.Stage2.HostPortRawAgreement
import FormLang.Stage2.HostPortVerified

/-!
# Slot 21's six guest commands at the physical caller

`Sent.guest` supplies a real service execution and its caller continuation
from an interior guest return alone. A measured service can additionally
check the same invocation via `Run.action`. `Steps.guest` splits a trace at
a specified occurrence, even among repeated identical calls. The old
abstract service's scratch values need not coincide with the real ones:
`Matched` compares all observable bytes and live registers and provides
an `Action` using the fetched exit state itself.

As in LinuxExec and HostPort, the checked RX image is immutable, data RAM
translation is stable, and no signals, CET, MMIO, other agents, faults or
kernel transitions interrupt a returning call. `Deep w 248` describes the
additional ordinary stack translation. No SYSV alignment, successful
parser/checker, carry condition, or zero initial scratch is required.
-/
namespace FormLang.Stage2.HostPort
open Artifact (Bytes)
open LinuxExec (State returnIP)
open LinuxSeed (verify)
open ProofDriver (Invocation)
open HostedProof (GuestCommand)
open Invoke (Start Run Matches answer invocation)

variable {bs : Bytes} {w : Window} {x a b y caller initial post : State} {d : Deep w 248}
  {ev : Event} {r : Invocation} {ip start n exit : Nat} {history : List Event} {s : Isa.MSt}
  {extra : Nat → Invocation → Prop} {service : Service}

theorem Invoke.Run.op (run : Run bs d ev ip x y r) (cmd : GuestCommand ev) : HostedProof.Op ev :=
  .invoke cmd (matches_iff.mp run.matches).1

/-- On a measured path, `check` must be for this native execution, not a
separate guest realization of the same logical input. -/
theorem Invoke.Run.action (run : Run bs d ev ip (HostPort.push w ip caller) y r)
    (sent : Sent w initial s ev caller) (stack : Stack w) (cmd : GuestCommand ev)
    (check : extra ev.command r) (history : List Event) :
    Action bs w (HostedProof.ports bs extra) history ev ip caller (HostPort.push w ip caller) 0x348 y (pop y) ∧
    Rel w initial {s with mem := ev.after} (pop y) := by
  have op := run.op cmd
  have edge := run.endpoint
  exact ⟨⟨sent.called stack run.request.site,run.request,op.command,⟨op,fun _ => ⟨r,run.nested,check⟩⟩,
    edge.landing,edge.effect,edge.pop,edge.pad⟩,sent.resume stack edge.effect⟩

/-- Request carries no constraint on the reply, so the returned event
can be installed without independently guessing the value of `after`. -/
theorem Sent.guest (sent : Sent w initial s ev caller) (ok : verify bs = true) (stack : Stack w)
    (site : Site bs ip) (d : Deep w 248) (cmd : GuestCommand ev) (history : List Event) :
    ∃ start a, Start bs d (HostPort.push w ip caller) start a ∧
      ∀ ⦃n b⦄, LinuxExec.Steps bs w.env start a returnIP b n →
        let r := invocation d start a n b
        let e := answer ev r
        ∃ y, Run bs d e ip (HostPort.push w ip caller) y r ∧
          Action bs w (HostedProof.ports bs (fun _ _ => True)) history e ip caller
            (HostPort.push w ip caller) 0x348 y (pop y) ∧ Rel w initial {s with mem := e.after} (pop y) := by
  have req := sent.request stack site
  obtain ⟨start,a,st⟩ := req.guest_start ok d cmd
  refine ⟨start,a,st,?_⟩
  intro n b interior
  obtain ⟨y,run⟩ := st.complete req stack interior
  have issued : Sent w initial s (answer ev (invocation d start a n b)) caller :=
    ⟨sent.toRel,sent.issued,sent.rax,sent.rdx,sent.cf,sent.zf⟩
  exact ⟨y,run,run.action (extra := fun _ _ => True) issued stack cmd trivial history⟩

namespace Invoke

/-- A proof about a concrete machine path together with its observable
agreement with the old event realization at the service and caller exits. -/
structure Matched (bs : Bytes) {w : Window} (d : Deep w 248) (ev : Event) (ip : Nat)
    (x y post z : State) (r : Invocation) : Prop extends Run bs d ev ip x z r where
  returned : Raw.Agrees w z y
  resumed : Raw.Agrees w (pop z) post

/-- Interior termination is a real residual obligation. For any return,
the exact comparison against the caller event decides whether it matches. -/
def Observed (bs : Bytes) {w : Window} (d : Deep w 248) (ev : Event) (ip : Nat)
    (x y post : State) : Prop :=
  ∃ start a, Start bs d x start a ∧ ∀ ⦃n b⦄, LinuxExec.Steps bs w.env start a returnIP b n →
    let r := invocation d start a n b
    Matches ev r ↔ ∃ z, Matched bs d ev ip x y post z r

end Invoke

theorem Landing.guest (land : Landing bs ev exit) (cmd : GuestCommand ev) : exit = 0x348 := by
  unfold GuestCommand at cmd
  cases land <;> omega

theorem Action.guest (act : Action bs w service history ev ip caller x exit y post)
    (ok : verify bs = true) (stack : Stack w) (d : Deep w 248) (cmd : GuestCommand ev) :
    exit = 0x348 ∧ Invoke.Observed bs d ev ip x y post := by
  obtain ⟨start,a,st⟩ := act.request.guest_start ok d cmd
  refine ⟨act.landing.guest cmd,start,a,st,?_⟩
  intro n b interior
  constructor
  · intro same
    obtain ⟨z,run⟩ := st.at_event act.request stack interior same
    have agree := Raw.agree run.endpoint.effect act.effect
    exact ⟨z,run,agree,by rw [Raw.post_eq act ok stack]; exact agree.pop⟩
  · rintro ⟨_,matched⟩; exact matched.matches

theorem Steps.guest {pc dst : Nat} {first last : State} {pre rest : List Event}
    (path : Steps bs w service history pc first dst last (pre ++ ev :: rest))
    (ok : verify bs = true) (stack : Stack w) (d : Deep w 248) (cmd : GuestCommand ev) :
    ∃ ip caller x y post,
      Steps bs w service history pc first (ip+31) caller pre ∧
      Action bs w service (history ++ pre) ev ip caller x 0x348 y post ∧
      Invoke.Observed bs d ev ip x y post ∧
      Steps bs w service ((history ++ pre) ++ [ev]) (ip+40) post dst last rest := by
  obtain ⟨ip,caller,x,exit,y,post,head,act,tail⟩ := path.at_event
  obtain ⟨rfl,observed⟩ := act.guest ok stack d cmd
  exact ⟨ip,caller,x,y,post,head,act,observed,tail⟩

end FormLang.Stage2.HostPort
