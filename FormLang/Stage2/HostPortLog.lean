import FormLang.Stage2.HostPortLogWrite

/-!
# Slot 21's checked diagnostic service at a physical caller occurrence

`Request.log` first executes to the actual write input, independently of
any OS reply. Every returning Linux syscall is then checked, including
short and error returns. Only a count for the complete text reaches RET.

`Request.log_possible` proves non-vacuity of the returning branch, not a
prediction of what Linux will do. The private stack need only cover this
print's byte count. A common `Deep w 0x20000` suffices via `Deep.shorten`.
`Service.endpoint` is about the very same exit state as the write proof,
so `HostPort.Realized` can resume the caller from it without identifying
arbitrary scratch registers or stack data from another run.
-/
namespace FormLang.Stage2.HostPort
open Artifact (Bytes)
open LinuxExec (State)
open LinuxSeed (verify)
open ProofJobs (Cells)

variable {bs : Bytes} {w : Window} {ev : Event} {ip a : Nat} {x u reply y : State} {data : Cells}

namespace Log

/-- Returning service, indexed by the actual post-CALL and pre-RET states.
The same raw reply accounts for the delivered bytes and the fetched branch. -/
structure Service (bs : Bytes) (w : Window) (ev : Event) (ip : Nat) (x : State)
    (data : Cells) (y : State) : Prop where
  write : ∃ u reply, Returned bs w ev ip x data u reply ∧ Delivered w u reply data ∧ y = finish u reply

theorem Service.endpoint (s : Service bs w ev ip x data y) :
    CheckedIO.Endpoint bs w ev ip x 0x2a8 y := by
  obtain ⟨_,_,ret,_,rfl⟩ := s.write
  exact ret.endpoint

/-- At the C3 itself RAX still carries the count. In RAM even the private
scratch bytes outside the actual buffer remain untouched. -/
theorem Service.result (s : Service bs w ev ip x data y) :
    text ev = data ∧ (y.reg .rax).toNat = data.length ∧
    Print.Filled w data data.length x.mem y.mem ∧ Print.Data w.env y.mem (Print.buffer w data.length) data := by
  obtain ⟨u,reply,ret,seen,rfl⟩ := s.write
  have ready := ret.run.toReady
  have mem : (finish u reply).mem = u.mem := (ret.observed (seen.count.trans ready.count.symm)).2
  rw [mem]
  exact ⟨text_eq ready.print,seen.count,ready.filled,ready.filled.read ready.deep⟩

/-- Lift a particular observed return, not just a selected success witness. -/
theorem Returned.service (ret : Returned bs w ev ip x data u reply) (ok : verify bs = true)
    (stack : Stack w) : Service bs w ev ip x data (finish u reply) := by
  have ready := ret.run.toReady
  have full := ((ready.returned_iff ok stack).mp ret).1
  exact ⟨⟨u,reply,ret,ready.full_iff.mpr full,rfl⟩⟩

end Log

/-- The input to 0F 05 is chosen before quantifying over the raw replies.
`Watch` asks only for the ordinary RAM and DF frame on a full write. -/
theorem Request.log (req : Request bs w ev ip x) (ok : verify bs = true) (stack : Stack w)
    (cmd : HostedProof.Print a data ev) (bounds : Print.Bounds a data) (deep : Deep w data.length) :
    ∃ u, Log.Ready bs w ev ip x data u ∧ ∀ reply, Log.Watch u reply →
      (Log.Delivered w u reply data ∧ Log.Returned bs w ev ip x data u reply) ∨
      (¬Log.Delivered w u reply data ∧ Log.Refused bs w ev ip x data u reply) := by
  obtain ⟨u,h⟩ := req.log_ready ok cmd bounds deep
  refine ⟨u,h,?_⟩
  intro reply os
  rcases h.outcome ok stack os with ⟨full,ret⟩|⟨miss,bad⟩
  · exact .inl ⟨h.full_iff.mpr full,ret⟩
  · exact .inr ⟨fun seen => miss seen.count,bad⟩

/-- Construct a legal OS reply from the actual RDX and buffered memory.
A returning trace may use this witness. No such reply is assumed to occur. -/
theorem Request.log_possible (req : Request bs w ev ip x) (ok : verify bs = true) (stack : Stack w)
    (cmd : HostedProof.Print a data ev) (bounds : Print.Bounds a data) (deep : Deep w data.length) :
    ∃ y, Log.Service bs w ev ip x data y := by
  obtain ⟨u,h,watch⟩ := req.log ok stack cmd bounds deep
  let reply := u.set .rax (u.reg .rdx)
  have os : Log.Watch u reply := fun _ => ⟨h.saved.df,rfl⟩
  have full : (reply.reg .rax).toNat = data.length := h.count
  obtain ⟨seen,ret⟩ := (watch reply os).resolve_right (fun bad => bad.1 (h.full_iff.mpr full))
  exact ⟨Log.finish u reply,⟨⟨u,reply,ret,seen,rfl⟩⟩⟩

end FormLang.Stage2.HostPort
