import FormLang.Stage2.HostPortLogPacket

/-!
# The checked logger's continuation

The comparison uses the raw 64-bit RAX and the RDX preserved by the Linux
syscall convention. Only an exact count falls through to ADD RSP,RDX.
A mismatch takes the fetched exit(125) path without restoring RSP. For an
empty input JRCXZ jumps directly to ADD, without any syscall or stack data.
-/
namespace FormLang.Stage2.HostPort
open Artifact (Bytes)
open LinuxExec (State)
open LinuxSeed (verify hostWords)
open ProofJobs (Cells)
open CheckedIO (addSPd fetched Endpoint Bad)

namespace Log

/-- Boundary at the actual write. Only on the continuation path do we need
clear DF and the ordinary-memory frame of a write from userspace. No count,
errno, particular caller memory, or delivered text is prescribed here. -/
def Watch (u reply : State) : Prop :=
  (reply.reg .rax).toNat = (Raw.args u).arg3 → reply.df = false ∧ reply.mem = u.mem

def tested (u reply : State) :=
  CheckedIO.cmp (Raw.resume u reply) (reply.reg .rax).toNat (u.reg .rdx).toNat

def finish (u reply : State) := addSPd (tested u reply)

structure Run (bs : Bytes) (w : Window) (ev : Event) (ip : Nat) (x : State)
    (data : Cells) (u reply : State) (dst : Nat) : Prop extends Ready bs w ev ip x data u where
  syscall : Raw.Syscall bs 0x29a u (arguments w x data.length) reply 0x29c (Raw.resume u reply)
  check : CheckedIO.Steps bs w.env 0x29c (Raw.resume u reply) dst (tested u reply) 2

structure Returned (bs : Bytes) (w : Window) (ev : Event) (ip : Nat) (x : State)
    (data : Cells) (u reply : State) : Prop where
  run : Run bs w ev ip x data u reply 0x2a5
  observed : Watch u reply
  release : CheckedIO.Steps bs w.env 0x2a5 (tested u reply) 0x2a8 (finish u reply) 1
  endpoint : Endpoint bs w ev ip x 0x2a8 (finish u reply)

structure Refused (bs : Bytes) (w : Window) (ev : Event) (ip : Nat) (x : State)
    (data : Cells) (u reply : State) : Prop where
  run : Run bs w ev ip x data u reply 0x16d
  exit : Bad bs w (tested u reply)

def Outcome (bs : Bytes) (w : Window) (ev : Event) (ip : Nat) (x : State)
    (data : Cells) (u reply : State) :=
  ((reply.reg .rax).toNat = data.length ∧ Returned bs w ev ip x data u reply) ∨
  ((reply.reg .rax).toNat ≠ data.length ∧ Refused bs w ev ip x data u reply)

variable {bs : Bytes} {w : Window} {ev : Event} {x u reply : State} {ip a n dst : Nat} {data : Cells}

theorem Ready.count (h : Ready bs w ev ip x data u) : (Raw.args u).arg3 = data.length :=
  congrArg LinuxPort.Call.arg3 h.args

/-- No OS premise at all to determine the next PC, including for out-of-range
return codes. The comparison is not just a test for a negative result. -/
theorem Ready.run (h : Ready bs w ev ip x data u) (ok : verify bs = true) (reply : State) :
    Run bs w ev ip x data u reply (if (reply.reg .rax).toNat = data.length then 0x2a5 else 0x16d) := by
  refine ⟨h,⟨Raw.fetch_syscall ok (by decide),h.args,rfl,rfl⟩,?_⟩
  refine .step (op := .basic (.cmpR 0 2)) (len := 3) (next := 0x29f) (y := tested u reply)
    (fetched ok rfl) rfl ?_
  refine .step (op := .basic (.jcc .ne (-312))) (len := 6) (fetched ok rfl) ?_ .refl
  let v := tested u reply
  change (if !decide ((reply.reg .rax).toNat = (Raw.args u).arg3) then
    LinuxExec.jump 0x2a5 (-312) v else some (0x2a5,v)) = _
  rw [h.count]
  by_cases full : (reply.reg .rax).toNat = data.length
  · rw [ite_eq_left full,decide_eq_true full]; rfl
  · rw [ite_eq_right full,decide_eq_false full]; rfl

theorem Run.branch (r : Run bs w ev ip x data u reply dst) (ok : verify bs = true) :
    dst = if (reply.reg .rax).toNat = data.length then 0x2a5 else 0x16d :=
  (r.check.unique (r.toReady.run ok reply).check).1

private theorem release (ok : verify bs = true) (w : Window) (v : State) :
    CheckedIO.Steps bs w.env 0x2a5 v 0x2a8 (addSPd v) 1 :=
  .step (op := .addSPd) (len := 3) (fetched ok rfl) rfl .refl

private theorem restored (s : Print.Saved x ev.command n u) (ram : Mapped w u.mem ev.after)
    (frame : ∀ p, ¬Private w p → u.mem p = x.mem p) : Effect w x ev (addSPd u) := by
  refine ⟨ram,?_,?_,s.df,fun p _ => frame p⟩
  · intro q live
    refine Eq.trans ?_ (s.keep q live)
    rcases live with rfl | rfl | rfl | rfl | rfl <;> rfl
  · change u.reg .rsp + u.reg .rdx = _
    rw [s.sp,s.length,UInt64.sub_add_cancel]

private theorem Ready.effect (h : Ready bs w ev ip x data u) (os : Watch u reply)
    (full : (reply.reg .rax).toNat = data.length) : Effect w x ev (finish u reply) := by
  obtain ⟨df,mem⟩ := os (full.trans h.count.symm)
  have regs : Print.Saved x ev.command data.length (tested u reply) :=
    ⟨fun q live => (Raw.resume_live u reply live).trans (h.saved.keep q live),
      h.saved.r9,h.saved.r10,h.saved.code,h.saved.length,h.saved.sp,df⟩
  apply restored regs
  · change Mapped w reply.mem _
    rw [mem,h.print.after]; exact h.filled.mapped h.deep h.request.ram
  · intro p outside
    change reply.mem p = _
    rw [mem]; exact h.filled.saved h.deep p outside

/-- A path to RET forces the count, by determinism of the two instructions
following SYSCALL. Conversely, every frame-respecting full reply works. -/
theorem Ready.returned_iff (h : Ready bs w ev ip x data u) (ok : verify bs = true) (stack : Stack w) :
    Returned bs w ev ip x data u reply ↔ (reply.reg .rax).toNat = data.length ∧ Watch u reply := by
  constructor
  · intro ret
    have branch := ret.run.branch ok
    split at branch
    · exact ⟨by assumption,ret.observed⟩
    · exact False.elim ((by decide : 0x2a5 ≠ 0x16d) branch)
  · rintro ⟨full,os⟩
    have run := h.run ok reply
    rw [ite_eq_left full] at run
    exact ⟨run,os,release ok w _,CheckedIO.endpoint h.request ok stack
      (.log (.inl h.print.command)) (h.effect os full)⟩

/-- A failed count needs neither a memory frame nor a usable RET slot. -/
theorem Ready.refused_iff (h : Ready bs w ev ip x data u) (ok : verify bs = true) :
    Refused bs w ev ip x data u reply ↔ (reply.reg .rax).toNat ≠ data.length := by
  constructor
  · intro bad eq
    have branch := bad.run.branch ok
    rw [ite_eq_left eq] at branch
    exact (by decide : 0x16d ≠ 0x2a5) branch
  · intro miss
    have run := h.run ok reply
    rw [ite_eq_right miss] at run
    exact ⟨run,CheckedIO.bad ok w _⟩

theorem Ready.outcome (h : Ready bs w ev ip x data u) (ok : verify bs = true) (stack : Stack w)
    (os : Watch u reply) : Outcome bs w ev ip x data u reply := by
  by_cases full : (reply.reg .rax).toNat = data.length
  · exact .inl ⟨full,(h.returned_iff ok stack).mpr ⟨full,os⟩⟩
  · exact .inr ⟨full,(h.refused_iff ok).mpr full⟩

structure Empty (bs : Bytes) (w : Window) (ev : Event) (ip : Nat) (x : State) (a : Nat) : Prop where
  opened : Print.Opened bs w x ev a 0
  release : CheckedIO.Steps bs w.env 0x2a5 (Print.allocated x ev a 0) 0x2a8
    (addSPd (Print.allocated x ev a 0)) 1
  endpoint : Endpoint bs w ev ip x 0x2a8 (addSPd (Print.allocated x ev a 0))

end Log

/-- Count zero still checks the starting address, but requires no deeper
stack mapping, OS reply, or assumption of a successful zero-byte write. -/
theorem Request.log_empty {bs : Bytes} {w : Window} {ev : Event} {ip a : Nat} {x : State}
    (req : Request bs w ev ip x) (ok : verify bs = true) (stack : Stack w)
    (cmd : HostedProof.Print a [] ev) (start : a < hostWords) : Log.Empty bs w ev ip x a := by
  have span : Print.Span a 0 := ⟨by decide,start,Nat.le_of_lt start⟩
  have h := Print.open_buffer req ok (Print.packet cmd) span
  refine ⟨h,Log.release ok w _,CheckedIO.endpoint req ok stack (.log (.inl cmd.command)) ?_⟩
  apply Log.restored h.saved
  · rw [h.mem,cmd.after]; exact req.ram
  · intro p _; rw [h.mem]

end FormLang.Stage2.HostPort
