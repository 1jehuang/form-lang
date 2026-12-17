import FormLang.Stage2.HostPortRawPacket
import FormLang.Stage2.HostPortRawAgreement
import FormLang.Stage2.HostPortResetEndpoint
import FormLang.Stage2.HostPortSyscall

/-!
# Command 4 at a reached file-service occurrence

Run from the physical CALL target through the verified launcher's MOVs,
one returning Linux syscall, the result store, RET and four caller NOPs.
The same translated byte window is used throughout. `Request.raw` needs
only a raw OS packet, not a prior service effect. Given an existing action,
`Action.raw` compares it to *every* matching physical return, without
equating the old action's arbitrary scratch state to the actual one.
`run.endpoint.action act` yields an action using the fetched state itself.
-/
namespace FormLang.Stage2.HostPort
open Artifact (Bytes)
open LinuxExec (State)
open LinuxSeed (verify)
open SimdGuest.Host (lower)
open HostedFile (St Reply sys)

variable {bs : Bytes} {w : Window} {s : St} {r : Reply} {ip exit : Nat}
  {caller x y post reply z : State} {service : Service} {history : List Event}

namespace Raw

/-- No branch on the syscall result. Even the instruction that writes
RAX is independent of the packet specification. -/
structure Body (bs : Bytes) (w : Window) (s : St) (x reply z : State) : Prop where
  setup : Handoff bs w x (Isa.upd s.mem 9999 4)
  syscall : Syscall bs 0x2e9 (atSyscall x s) (HostedFile.call s.mem) reply 0x2eb
    (resume (atSyscall x s) reply)
  store : Moves bs w.env 0x2eb (resume (atSyscall x s) reply) 0x2ef z 1
  written : z = stored w (atSyscall x s) reply

theorem body (req : Request bs w (sys s r) ip x) (ok : verify bs = true) (reply : State) :
    Body bs w s x reply (stored w (atSyscall x s) reply) := by
  have h := handoff req ok rfl
  exact ⟨h,⟨h.syscall,h.input,rfl,rfl⟩,return_store ok w _ reply rfl,rfl⟩

structure Run (bs : Bytes) (w : Window) (s : St) (r : Reply) (ip : Nat) (x reply z : State) : Prop
    extends Body bs w s x reply z where
  request : Request bs w (sys s r) ip x
  packet : Packet w (atSyscall x s) r reply
  endpoint : CheckedIO.Endpoint bs w (sys s r) ip x 0x2ef z

/-- The eight result bytes are the only physical bytes the launcher
changes after the kernel. No successful count or syscall status is needed. -/
theorem Run.result (run : Run bs w s r ip x reply z) :
    (z.reg .rax).toNat = r.rc ∧ w.word z.mem (lower 9987) = r.rc ∧
    (∀ p, p ∉ w.ps (lower 9987) → z.mem p = reply.mem p) ∧
    (∀ p, OffRAM w p → z.mem p = x.mem p) := by
  rw [run.written]
  refine ⟨run.packet.rc,?_,store_frame _ _ _,?_⟩
  · exact (fullPut w (a := 9987) (by decide) reply.mem _ (reply.reg .rax).toNat_lt).trans run.packet.rc
  · intro p off
    exact (store_frame _ _ _ p (off 9987 (by decide))).trans (run.packet.frame p off)

structure Matched (bs : Bytes) (w : Window) (s : St) (r : Reply) (ip : Nat)
    (x y post reply z : State) : Prop extends Run bs w s r ip x reply z where
  exit : Agrees w z y
  resumed : Agrees w (pop z) post

structure Observed (bs : Bytes) (w : Window) (s : St) (r : Reply) (ip : Nat)
    (x y post : State) : Prop where
  watched : ∀ reply, Packet w (atSyscall x s) r reply →
    ∃ z, Matched bs w s r ip x y post reply z
  possible : ∃ reply z, Matched bs w s r ip x y post reply z

end Raw

/-- Execute the file-service path for the specified raw reply. The popped
RIP is read from the physical stack, not an input to the OS contract. -/
theorem Request.raw (req : Request bs w (sys s r) ip x) (ok : verify bs = true) (stack : Stack w)
    (os : Raw.Packet w (Raw.atSyscall x s) r reply) :
    ∃ z, Raw.Run bs w s r ip x reply z :=
  ⟨_,Raw.body req ok reply,req,os,CheckedIO.endpoint req ok stack (.system rfl) (os.effect req.ram)⟩

theorem Action.raw (act : Action bs w service history (sys s r) ip caller x exit y post)
    (ok : verify bs = true) (stack : Stack w) :
    exit = 0x2ef ∧ Raw.Observed bs w s r ip x y post := by
  have watched (reply) (os : Raw.Packet w (Raw.atSyscall x s) r reply) :
      ∃ z, Raw.Matched bs w s r ip x y post reply z := by
    obtain ⟨z,run⟩ := act.request.raw ok stack os
    have same := Raw.agree run.endpoint.effect act.effect
    refine ⟨z,run,same,?_⟩
    rw [Raw.post_eq act ok stack]
    exact same.pop
  obtain ⟨reply,os⟩ := Raw.Packet.realize w (Raw.atSyscall x s) r
  exact ⟨act.landing.command4 rfl,watched,reply,watched reply os⟩

/-- Split at this occurrence, even if a previous syscall used identical
arguments. The suffix retains the original post-state and full history. -/
theorem Steps.raw {pc dst : Nat} {start last : State} {pre rest : List Event}
    (path : Steps bs w service history pc start dst last (pre ++ sys s r :: rest))
    (ok : verify bs = true) (stack : Stack w) :
    ∃ ip caller x y post,
      Steps bs w service history pc start (ip+31) caller pre ∧
      Action bs w service (history ++ pre) (sys s r) ip caller x 0x2ef y post ∧
      Raw.Observed bs w s r ip x y post ∧
      Steps bs w service ((history ++ pre) ++ [sys s r]) (ip+40) post dst last rest := by
  obtain ⟨ip,caller,x,exit,y,post,head,act,tail⟩ := path.at_event
  obtain ⟨rfl,seen⟩ := act.raw ok stack
  exact ⟨ip,caller,x,y,post,head,act,seen,tail⟩

end FormLang.Stage2.HostPort
