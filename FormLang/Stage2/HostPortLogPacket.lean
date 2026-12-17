import FormLang.Stage2.HostPortPrintLoop

/-!
# Slot 21 at the diagnostic write syscall

The nonempty packet takes the copying path, not the zero-count bypass.
Execute LEA EDI,[R8-1], MOV RSI,RSP and MOV EAX,1. In particular it is
RSP, not the end pointer left in RDI by STOSB, that supplies the bytes.
No OS reply or service effect is needed to reach this boundary.
-/
namespace FormLang.Stage2.HostPort
open Artifact (Bytes)
open LinuxExec (State)
open LinuxSeed (verify)
open ProofJobs (Cells)
open CheckedIO (fetched)

namespace Log

/-- The packet as read from the original host words, before the copy. -/
def text (ev : Event) := ProofDriver.read ev.before (ev.before 9996) (ev.before 9997)

/-- All seven register values, even the three ignored by Linux write. -/
def arguments (w : Window) (x : State) (n : Nat) : LinuxPort.Call :=
  ⟨1,1,Print.buffer w n,n,(x.reg .r10).toNat,2,(x.reg .r9).toNat⟩

structure Ready (bs : Bytes) (w : Window) (ev : Event) (ip : Nat) (x : State)
    (data : Cells) (u : State) : Prop where
  request : Request bs w ev ip x
  print : HostedProof.Print (ev.before 9996) data ev
  bounds : Print.Bounds (ev.before 9996) data
  dispatch : Dispatch.Steps bs 0x180 x 0x19c (x.setFlags true false) 6
  setup : CheckedIO.Steps bs w.env 0x19c (x.setFlags true false) 0x29a u (10+14+data.length*3+3)
  args : Raw.args u = arguments w x data.length
  saved : Print.Saved x ev.command data.length u
  deep : Deep w data.length
  filled : Print.Filled w data data.length x.mem u.mem

variable {bs : Bytes} {w : Window} {ev : Event} {ip a : Nat} {x u : State} {data : Cells}

theorem text_eq (cmd : HostedProof.Print a data ev) : text ev = data := by
  rw [text,cmd.addr,cmd.len,ProofDriver.read_eq cmd.data]

/-- Byte loads through the actual syscall input registers. -/
theorem Ready.bytes (h : Ready bs w ev ip x data u) :
    Print.Data w.env u.mem (Raw.args u).arg2 data := by
  rw [h.args]; exact h.filled.read h.deep

private def prepare (v : State) := ((v.set .rdi 1).set .rsi (v.reg .rsp)).set .rax 1

private theorem setup (ok : verify bs = true) (w : Window) (cmd : u.reg .r8 = 2) :
    CheckedIO.Steps bs w.env 0x28e u 0x29a (prepare u) 3 := by
  let v := u.set .rdi 1
  refine .step (op := .leaDI8 255) (len := 4) (next := 0x292) (y := v)
    (fetched ok rfl) ?_ ?_
  · change some (0x292,u.set .rdi (UInt64.ofNat
      ((((u.reg .r8).toNat : Int) + LinuxExec.signed8 255) % (2^32 : Int)).toNat)) = _
    rw [cmd]; rfl
  refine .step (op := .movSIsp) (len := 3) (next := 0x295) (y := v.set .rsi (u.reg .rsp))
    (fetched ok rfl) rfl ?_
  exact .step (op := .basic (.mov 0 1)) (len := 5) (fetched ok rfl) rfl .refl

private theorem saved (h : Print.Saved x ev.command data.length u) :
    Print.Saved x ev.command data.length (prepare u) := by
  refine ⟨?_,h.r9,h.r10,h.code,h.length,h.sp,h.df⟩
  intro q live
  refine Eq.trans ?_ (h.keep q live)
  rcases live with rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem args (req : Request bs w ev ip x) (s : Print.Saved x ev.command data.length u)
    (cmd : u.reg .r8 = 2) (bounds : Print.Bounds a data) (deep : Deep w data.length) :
    Raw.args (prepare u) = arguments w x data.length := by
  have count : (u.reg .rdx).toNat = data.length := by
    rw [s.length]; exact Nat.mod_eq_of_lt (by have := bounds.cap; omega)
  change LinuxPort.Call.mk 1 1 (u.reg .rsp).toNat (u.reg .rdx).toNat (u.reg .r10).toNat
    (u.reg .r8).toNat (u.reg .r9).toNat = _
  rw [s.address deep req.sp bounds.cap,count,s.r10,cmd,s.r9]; rfl

end Log

variable {bs : Bytes} {w : Window} {ev : Event} {ip a : Nat} {x : State} {data : Cells}

theorem Request.log_ready (req : Request bs w ev ip x) (ok : verify bs = true)
    (cmd : HostedProof.Print a data ev) (bounds : Print.Bounds a data) (deep : Deep w data.length) :
    ∃ u, Log.Ready bs w ev ip x data u := by
  have pkt := Print.packet cmd
  have opened := Print.open_buffer req ok pkt bounds.toSpan
  obtain ⟨v,copy,cur⟩ := Print.copy req ok pkt bounds deep opened
  have start := opened.setup
  rw [ite_eq_right (Nat.ne_of_gt bounds.positive)] at start
  have code : v.reg .r8 = 2 := by rw [cur.code,cmd.command]; rfl
  have body := ((opened.loaded.reads.trans start).trans copy).trans (Log.setup ok w code)
  exact ⟨Log.prepare v,req,by rw [cmd.addr]; exact cmd,by rw [cmd.addr]; exact bounds,
    opened.loaded.dispatch,body,Log.args req cur.toSaved code bounds deep,Log.saved cur.toSaved,deep,
    cur.written⟩

end FormLang.Stage2.HostPort
