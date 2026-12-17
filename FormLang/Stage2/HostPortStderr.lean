import FormLang.Stage2.HostPortLogReturn

/-!
# Command 3 at a physical caller

The shared print path saves the command in R8D before copying the bytes.
The fetched LEA therefore selects fd 2, not the stdout descriptor used by
slot 21. A full count accounts for the bytes at the actual syscall buffer
under the Linux write interpretation. Neither that return nor the external
destination of fd 2 is guaranteed by the machine proof.
-/
namespace FormLang.Stage2.HostPort
open Artifact (Bytes)
open LinuxExec (State)
open LinuxSeed (verify)
open ProofJobs (Cells)
open CheckedIO (fetched)

variable {bs : Bytes} {w : Window} {ev : Event} {ip a : Nat} {x u reply y : State} {data : Cells}

namespace Stderr

def arguments (w : Window) (x : State) (n : Nat) : LinuxPort.Call :=
  ⟨1,2,Print.buffer w n,n,(x.reg .r10).toNat,3,(x.reg .r9).toNat⟩

structure Ready (bs : Bytes) (w : Window) (ev : Event) (ip : Nat) (x : State)
    (data : Cells) (u : State) : Prop where
  request : Request bs w ev ip x
  command : ev.command = 3
  packet : Print.Packet (ev.before 9996) data ev
  bounds : Print.Bounds (ev.before 9996) data
  dispatch : Dispatch.Steps bs 0x180 x 0x19c (x.setFlags true false) 6
  setup : CheckedIO.Steps bs w.env 0x19c (x.setFlags true false) 0x29a u (10+14+data.length*3+3)
  args : Raw.args u = arguments w x data.length
  saved : Print.Saved x ev.command data.length u
  deep : Deep w data.length
  filled : Print.Filled w data data.length x.mem u.mem

private def prepare (v : State) := ((v.set .rdi 2).set .rsi (v.reg .rsp)).set .rax 1

private theorem setup (ok : verify bs = true) (w : Window) (code : u.reg .r8 = 3) :
    CheckedIO.Steps bs w.env 0x28e u 0x29a (prepare u) 3 := by
  let v := u.set .rdi 2
  refine .step (op := .leaDI8 255) (len := 4) (next := 0x292) (y := v) (fetched ok rfl) ?_ ?_
  · change some (0x292,u.set .rdi (UInt64.ofNat
      ((((u.reg .r8).toNat : Int) + LinuxExec.signed8 255) % (2^32 : Int)).toNat)) = _
    rw [code]; rfl
  refine .step (op := .movSIsp) (len := 3) (next := 0x295) (y := v.set .rsi (u.reg .rsp))
    (fetched ok rfl) rfl ?_
  exact .step (op := .basic (.mov 0 1)) (len := 5) (fetched ok rfl) rfl .refl

end Stderr

/-- No reply is needed to reach write(2, RSP, RDX). -/
theorem Request.stderr_ready (req : Request bs w ev ip x) (ok : verify bs = true)
    (cmd : ev.command = 3) (packet : Print.Packet a data ev) (bounds : Print.Bounds a data)
    (deep : Deep w data.length) : ∃ u, Stderr.Ready bs w ev ip x data u := by
  have opened := Print.open_buffer req ok packet bounds.toSpan
  obtain ⟨v,copy,cur⟩ := Print.copy req ok packet bounds deep opened
  have start := opened.setup
  rw [ite_eq_right (Nat.ne_of_gt bounds.positive)] at start
  have code : v.reg .r8 = 3 := by rw [cur.code,cmd]; rfl
  have body := ((opened.loaded.reads.trans start).trans copy).trans (Stderr.setup ok w code)
  refine ⟨Stderr.prepare v,req,cmd,by rw [packet.addr]; exact packet,by rw [packet.addr]; exact bounds,
    opened.loaded.dispatch,body,?_,⟨?_,cur.r9,cur.r10,cur.code,cur.length,cur.sp,cur.df⟩,deep,cur.written⟩
  · have count : (v.reg .rdx).toNat = data.length := by
      rw [cur.length]; exact Nat.mod_eq_of_lt (by have := bounds.cap; omega)
    change LinuxPort.Call.mk 1 2 (v.reg .rsp).toNat (v.reg .rdx).toNat (v.reg .r10).toNat
      (v.reg .r8).toNat (v.reg .r9).toNat = _
    rw [cur.address deep req.sp bounds.cap,count,cur.r10,code,cur.r9]; rfl
  · intro q live
    refine Eq.trans ?_ (cur.keep q live)
    rcases live with rfl | rfl | rfl | rfl | rfl <;> rfl

namespace Stderr

/-- A full transfer, stated solely in terms of the syscall input and raw return. -/
structure Delivered (w : Window) (u reply : State) (out : Cells) : Prop where
  write : (Raw.args u).number = 1
  stderr : (Raw.args u).arg1 = 2
  requested : (Raw.args u).arg3 = out.length
  count : (reply.reg .rax).toNat = out.length
  reads : Print.Data w.env u.mem (Raw.args u).arg2 out

structure Run (bs : Bytes) (w : Window) (ev : Event) (ip : Nat) (x : State)
    (data : Cells) (u reply : State) (dst : Nat) : Prop extends Ready bs w ev ip x data u where
  syscall : Raw.Syscall bs 0x29a u (arguments w x data.length) reply 0x29c (Raw.resume u reply)
  check : CheckedIO.Steps bs w.env 0x29c (Raw.resume u reply) dst (Log.tested u reply) 2

theorem Ready.count (h : Ready bs w ev ip x data u) : (Raw.args u).arg3 = data.length :=
  congrArg LinuxPort.Call.arg3 h.args

theorem Ready.full_iff (h : Ready bs w ev ip x data u) :
    Delivered w u reply data ↔ (reply.reg .rax).toNat = data.length := by
  refine ⟨fun seen => seen.count,fun full => ⟨?_,?_,h.count,full,?_⟩⟩
  · rw [h.args]; rfl
  · rw [h.args]; rfl
  · rw [h.args]; exact h.filled.read h.deep

/-- Even a short count or errno takes the fetched comparison and branch. -/
theorem Ready.run (h : Ready bs w ev ip x data u) (ok : verify bs = true) (reply : State) :
    Run bs w ev ip x data u reply (if (reply.reg .rax).toNat = data.length then 0x2a5 else 0x16d) := by
  let v := Log.tested u reply
  refine ⟨h,⟨Raw.fetch_syscall ok (.inl rfl),h.args,rfl,rfl⟩,?_⟩
  refine .step (op := .basic (.cmpR 0 2)) (len := 3) (next := 0x29f) (y := v) (fetched ok rfl) rfl ?_
  refine .step (op := .basic (.jcc .ne (-312))) (len := 6) (fetched ok rfl) ?_ .refl
  change (if !decide ((reply.reg .rax).toNat = (Raw.args u).arg3) then
    LinuxExec.jump 0x2a5 (-312) v else some (0x2a5,v)) = _
  rw [h.count]
  by_cases full : (reply.reg .rax).toNat = data.length
  · rw [ite_eq_left full,decide_eq_true full]; rfl
  · rw [ite_eq_right full,decide_eq_false full]; rfl

theorem Ready.refused (h : Ready bs w ev ip x data u) (ok : verify bs = true)
    (miss : (reply.reg .rax).toNat ≠ data.length) :
    Run bs w ev ip x data u reply 0x16d ∧ CheckedIO.Bad bs w (Log.tested u reply) := by
  have run := h.run ok reply
  rw [ite_eq_right miss] at run
  exact ⟨run,CheckedIO.bad ok w _⟩

structure Returned (bs : Bytes) (w : Window) (ev : Event) (ip : Nat) (x : State)
    (data : Cells) (u reply : State) : Prop where
  run : Run bs w ev ip x data u reply 0x2a5
  observed : Log.Watch u reply
  release : CheckedIO.Steps bs w.env 0x2a5 (Log.tested u reply) 0x2a8 (Log.finish u reply) 1
  endpoint : CheckedIO.Endpoint bs w ev ip x 0x2a8 (Log.finish u reply)

/-- The delivery and the path to RET use the same raw reply. -/
structure Service (bs : Bytes) (w : Window) (ev : Event) (ip : Nat) (x : State)
    (data : Cells) (y : State) : Prop where
  write : ∃ u reply, Returned bs w ev ip x data u reply ∧ Delivered w u reply data ∧ y = Log.finish u reply

theorem Service.endpoint (s : Service bs w ev ip x data y) :
    CheckedIO.Endpoint bs w ev ip x 0x2a8 y := by
  obtain ⟨_,_,ret,_,rfl⟩ := s.write
  exact ret.endpoint

theorem Service.result (s : Service bs w ev ip x data y) :
    Log.text ev = data ∧ (y.reg .rax).toNat = data.length ∧
    Print.Filled w data data.length x.mem y.mem ∧ Print.Data w.env y.mem (Print.buffer w data.length) data := by
  obtain ⟨u,reply,ret,seen,rfl⟩ := s.write
  have mem : (Log.finish u reply).mem = u.mem := (ret.observed (seen.count.trans seen.requested.symm)).2
  rw [mem]
  refine ⟨?_,seen.count,ret.run.filled,ret.run.filled.read ret.run.deep⟩
  rw [Log.text,ret.run.packet.len,ProofDriver.read_eq ret.run.packet.dataAt]

/-- The syscall ABI supplies the preserved registers. On success the OS
frame supplies only DF and memory, not an effect or a caller return. -/
theorem Ready.returned (h : Ready bs w ev ip x data u) (ok : verify bs = true) (stack : Stack w)
    (os : Log.Watch u reply) (full : (reply.reg .rax).toNat = data.length) :
    Returned bs w ev ip x data u reply := by
  have run := h.run ok reply
  rw [ite_eq_left full] at run
  refine ⟨run,os,?_,CheckedIO.endpoint h.request ok stack (.log (.inr h.command)) ?_⟩
  · exact .step (op := .addSPd) (len := 3) (fetched ok rfl) rfl .refl
  obtain ⟨df,mem⟩ := os (full.trans h.count.symm)
  refine ⟨?_,?_,?_,df,?_⟩
  · change Mapped w reply.mem _
    rw [mem,h.packet.after]; exact h.filled.mapped h.deep h.request.ram
  · intro q live
    refine Eq.trans ?_ (h.saved.keep q live)
    rcases live with rfl | rfl | rfl | rfl | rfl <;> rfl
  · change u.reg .rsp + u.reg .rdx = _
    rw [h.saved.sp,h.saved.length,UInt64.sub_add_cancel]
  · intro p _ outside
    change reply.mem p = _
    rw [mem]; exact h.filled.saved h.deep p outside

/-- Conversely, the fetched branch to ADD rules out every mismatched count. -/
theorem Returned.service (ret : Returned bs w ev ip x data u reply) (ok : verify bs = true) :
    Service bs w ev ip x data (Log.finish u reply) := by
  have h := ret.run.toReady
  refine ⟨⟨u,reply,ret,h.full_iff.mpr ?_,rfl⟩⟩
  by_cases full : (reply.reg .rax).toNat = data.length
  · exact full
  have bad := (h.refused ok full).1
  exact False.elim ((by decide : 0x2a5 ≠ 0x16d) (ret.run.check.unique bad.check).1)

end Stderr

/-- Witness a permitted full reply from the actual buffer count. This is
an existence statement, not a prediction about any Linux execution. -/
theorem Request.stderr_possible (req : Request bs w ev ip x) (ok : verify bs = true) (stack : Stack w)
    (cmd : ev.command = 3) (packet : Print.Packet a data ev) (bounds : Print.Bounds a data)
    (deep : Deep w data.length) : ∃ y, Stderr.Service bs w ev ip x data y := by
  obtain ⟨u,h⟩ := req.stderr_ready ok cmd packet bounds deep
  let reply := u.set .rax (u.reg .rdx)
  have os : Log.Watch u reply := fun _ => ⟨h.saved.df,rfl⟩
  exact ⟨_,(h.returned ok stack os h.count).service ok⟩

end FormLang.Stage2.HostPort
