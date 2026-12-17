import FormLang.Stage2.HostPortResetMachine
import FormLang.Stage2.HostPortResetMemory
import FormLang.Stage2.HostPortResetEndpoint

/-!
# Fetched reset of slot 21's entire guest arena

The ELF requests `madvise(0x18000000, 0x8000000, MADV_DONTNEED)`. There is
no machine clear loop here. The syscall's discard, for *private anonymous*
RAM, is the explicit `Watch` boundary. Its return value is not assumed.
TEST/JNE either admit the actual RET or reach the exit(125) syscall.
-/
namespace FormLang.Stage2.HostPort
open Artifact (Bytes)
open LinuxExec (State)
open LinuxSeed (verify guestBase guestWords)
open CheckedIO (fetched Endpoint Bad)

namespace Reset

def prepared (x : State) : State :=
  let base := (x.setFlags false true).set .rdi (UInt64.ofNat guestBase)
  let span := base.set .rsi (UInt64.ofNat (8*guestWords))
  (span.set .rdx 4).set .rax 28

/-- The last three registers are ignored by madvise but left exact. -/
def arguments (x : State) : LinuxPort.Call :=
  ⟨28,guestBase,8*guestWords,4,(x.reg .r10).toNat,(x.reg .r8).toNat,(x.reg .r9).toNat⟩

def finish (x reply : State) : State := (Raw.resume (prepared x) reply).test

structure Run (bs : Bytes) (w : Window) (x reply : State) (dst : Nat) : Prop where
  dispatch : Dispatch.Steps bs 0x180 x 0x2a9 (x.setFlags false true) 4
  setup : CheckedIO.Steps bs w.env 0x2a9 (x.setFlags false true) 0x2bd (prepared x) 4
  syscall : Raw.Syscall bs 0x2bd (prepared x) (arguments x) reply 0x2bf (Raw.resume (prepared x) reply)
  check : CheckedIO.Steps bs w.env 0x2bf (Raw.resume (prepared x) reply) dst (finish x reply) 2

structure Returned (bs : Bytes) (w : Window) (ev : Event) (ip : Nat) (x reply : State) : Prop where
  run : Run bs w x reply 0x2c8
  discard : Discard w (8*guestWords) x.mem (finish x reply).mem
  guest : ∀ i, i < guestWords → (LinuxExec.view w.toWindow (finish x reply)).mem i = 0
  endpoint : Endpoint bs w ev ip x 0x2c8 (finish x reply)

structure Refused (bs : Bytes) (w : Window) (x reply : State) : Prop where
  run : Run bs w x reply 0x16d
  exit : Bad bs w (finish x reply)

def Outcome (bs : Bytes) (w : Window) (ev : Event) (ip : Nat) (x reply : State) :=
  (reply.reg .rax = 0 ∧ Returned bs w ev ip x reply) ∨
  (reply.reg .rax ≠ 0 ∧ Refused bs w x reply)

variable {bs : Bytes} {w : Window} {x reply : State} {ev : Event} {ip : Nat}

private theorem setup (ok : verify bs = true) (w : Window) (x : State) :
    CheckedIO.Steps bs w.env 0x2a9 (x.setFlags false true) 0x2bd (prepared x) 4 := by
  let a := (x.setFlags false true).set .rdi (UInt64.ofNat guestBase)
  let b := a.set .rsi (UInt64.ofNat (8*guestWords))
  refine .step (op := .basic (.mov 7 0x18000000)) (len := 5) (next := 0x2ae) (y := a)
    (fetched ok rfl) rfl ?_
  refine .step (op := .basic (.mov 6 0x8000000)) (len := 5) (next := 0x2b3) (y := b)
    (fetched ok rfl) rfl ?_
  refine .step (op := .basic (.mov 2 4)) (len := 5) (next := 0x2b8) (y := b.set .rdx 4)
    (fetched ok rfl) rfl ?_
  exact .step (op := .basic (.mov 0 28)) (len := 5) (fetched ok rfl) rfl .refl

/-- No premise about OS behavior is needed to follow the return-code test. -/
theorem run (ok : verify bs = true) (w : Window) (command : (x.reg .rdx).toNat = 1) (reply : State) :
    Run bs w x reply (if reply.reg .rax = 0 then 0x2c8 else 0x16d) := by
  refine ⟨Dispatch.reset ok command,setup ok w x,⟨Raw.fetch_syscall ok (by decide),rfl,rfl,rfl⟩,?_⟩
  refine .step (op := .basic (.test 0)) (len := 3) (next := 0x2c2) (y := finish x reply)
    (fetched ok rfl) rfl ?_
  refine .step (op := .basic (.jcc .ne (-347))) (len := 6) (fetched ok rfl) ?_ .refl
  have flag : (finish x reply).zf = (reply.reg .rax == 0) := by
    change ((reply.reg .rax &&& reply.reg .rax) == 0) = _
    rw [UInt64.and_self]
  change (if !(finish x reply).zf then LinuxExec.jump 0x2c8 (-347) (finish x reply)
    else some (0x2c8,finish x reply)) = _
  rw [flag]
  by_cases rc : reply.reg .rax = 0
  · rw [ite_eq_left rc,rc]; rfl
  · rw [ite_eq_right rc,beq_eq_false_iff_ne.mpr rc]; rfl

theorem effect (req : Request bs w ev ip x) (cmd : HostedProof.Reset ev)
    (df : reply.df = false) (discard : Discard w (8*guestWords) x.mem reply.mem) :
    Effect w x ev (finish x reply) := by
  refine ⟨discard.mapped cmd req.ram,?_,rfl,df,fun _ hp _ => discard.off hp⟩
  intro q live
  rcases live with rfl | rfl | rfl | rfl | rfl <;> rfl

end Reset

variable {bs : Bytes} {w : Window} {x reply : State} {ev : Event} {ip : Nat}

theorem Request.reset (req : Request bs w ev ip x) (ok : verify bs = true) (stack : Stack w)
    (cmd : HostedProof.Reset ev) (os : Reset.Watch w x reply) : Reset.Outcome bs w ev ip x reply := by
  have run := Reset.run ok w (req.rdx.trans cmd.command) reply
  by_cases rc : reply.reg .rax = 0
  · rw [ite_eq_left rc] at run
    obtain ⟨df,discard⟩ := os rc
    exact .inl ⟨rc,run,discard,fun _ hi => discard.upper hi,
      CheckedIO.endpoint req ok stack (.reset cmd.command) (Reset.effect req cmd df discard)⟩
  · rw [ite_eq_right rc] at run
    exact .inr ⟨rc,run,CheckedIO.bad ok w _⟩

/-- Non-vacuity of the returning OS model for *any* dirty guest. This is
not a promise about which raw reply will be observed on Linux. -/
theorem Request.reset_possible (req : Request bs w ev ip x) (ok : verify bs = true)
    (stack : Stack w) (cmd : HostedProof.Reset ev) :
    ∃ reply, Reset.Watch w x reply ∧ Reset.Returned bs w ev ip x reply := by
  obtain ⟨m,h⟩ := Reset.Discard.possible w (8*guestWords) x.mem
  let reply : State := {x.set .rax 0 with mem := m}
  have os : Reset.Watch w x reply := fun _ => ⟨req.df,h⟩
  exact ⟨reply,os,((req.reset ok stack cmd os).resolve_right (fun bad => bad.1 rfl)).2⟩

end FormLang.Stage2.HostPort
