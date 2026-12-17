import FormLang.Stage2.HostedFileJournal
import FormLang.Stage2.ProofFileNative

/-!
# Physical witnesses for a selected slot-20 syscall

Split the implemented trace itself, including for repeated events. The
input is the state at SYSCALL, not the earlier CALL target. The raw OS
packet remains external. No status, filesystem effect or success of the
invocation is assumed here.
-/
namespace FormLang.Stage2
open Artifact (Bytes)
open HostPort (Window Event view)
open HostPath (Parts)
open LinuxExec (State returnIP)
open LinuxSeed (address imageBase hostWords)

namespace HostedFile.Journal

/-- Observations at the instruction, at kernel return and after the MOV
to word 9987. Only mapped words are identified with the logical event. -/
structure AtSyscall (w : Window) (e : Event) (input reply stored : State) : Prop where
  command : e.command = 4
  args : HostPort.Raw.args input = call e.before
  ram : ∀ i < hostWords, (view w input).mem i = e.before i
  reply_rax : (reply.reg .rax).toNat = e.after 9987
  rax : (stored.reg .rax).toNat = e.after 9987
  result : (view w stored).mem 9987 = e.after 9987

theorem AtSyscall.of_run {seed : Bytes} {w : Window} {t : St} {r : Reply} {ip : Nat}
    {u reply v : State} (raw : HostPort.Raw.Run seed w t r ip u reply v) :
    AtSyscall w (sys t r) (HostPort.Raw.atSyscall u t) reply v :=
  ⟨rfl,raw.syscall.input,raw.request.ram,raw.packet.rc,raw.result.1,raw.result.2.1⟩

variable {w : Window} {e : Event} {input reply stored : State}

theorem AtSyscall.load (live : AtSyscall w e input reply stored) {i : Nat} (hi : i < hostWords) :
    Hardware.MemoryAccess.load w.env input.mem (SimdGuest.Host.lower i) 8 = .ok (e.before i) := by
  rw [Hardware.MemoryAccess.load,HostPort.fullRead w hi,← live.ram i hi]; rfl

/-- The journal entry can be read at the actual syscall and result store. -/
theorem AtSyscall.packet_eq (live : AtSyscall w e input reply stored) :
    packet ⟨4,(view w input).mem,(view w stored).mem⟩ = packet e := by
  simp only [packet,live.command,live.result,live.ram 9980 (by decide),live.ram 9981 (by decide),
    live.ram 9982 (by decide),live.ram 9983 (by decide)]

theorem AtSyscall.read_bytes (live : AtSyscall w e input reply stored) {base n : Nat}
    (bound : base + (n+7)/8 ≤ hostWords) :
    bytes (view w input).mem base n = bytes e.before base n := by
  apply bytes_eq
  intro j hj
  exact live.ram _ (by omega)

/-- For a prepared write these buffers are present even when the syscall
fails. A stale pointer on an unrelated call does not identify a sibling. -/
structure Buffers (w : Window) (e : Event) (input : State) (a : Parts) (bs : Bytes)
    (wr : WriteReplies) : Prop where
  parent : bytes (view w input).mem 51000 (a.parent.length + 1) = a.parent ++ [0]
  destination : bytes (view w input).mem 52000 (a.name.length + 1) = a.name ++ [0]
  payload : bytes (view w input).mem 10000000 bs.length = bs
  sibling : Write.UsesStage e → Write.StageBytes a wr.opening (view w input).mem

theorem AtSyscall.buffers {m : Mem} {rd : ReadReplies} {wr : WriteReplies} {s : St}
    {es : List Event} {a : Parts} {bs : Bytes} (live : AtSyscall w e input reply stored)
    (post : Post m rd wr s es) (occurs : e ∈ es) (prep : HostPath.prepare m = some (a,bs)) :
    Buffers w e input a bs wr := by
  obtain ⟨req,mode,len⟩ := prepared prep
  have paths := post.paths a req e occurs live.command
  rw [Paths,ite_eq_right (Nat.not_le.mpr mode)] at paths
  have data := post.written a bs prep e occurs live.command
  have admitted := HostPath.prepare_exact.mp prep
  obtain ⟨parent,name⟩ := admitted.path.packed_bounds.2.2.2.2
  have cap := admitted.header.2.2.1
  have short : (Write.stage a wr.opening).length ≤ 42 := by
    rw [Write.stage,(HostPath.stageName_safe _ (bytes_length ..)).1]; split <;> decide
  refine ⟨(live.read_bytes ?_).trans paths.1,(live.read_bytes ?_).trans paths.2,
    (live.read_bytes ?_).trans data.payload,fun used => (live.read_bytes ?_).trans (data.sibling used)⟩
  all_goals unfold hostWords; omega

end HostedFile.Journal

namespace ProofGate.FileSlot
open HostedFile (Mem St ReadReplies WriteReplies)
open HostedFile.Journal (AtSyscall Buffers)

variable {seed : Bytes} {w : Window} {x y : State} {m : Mem} {s : St}
  {rd : ReadReplies} {wr : WriteReplies} {es pre post : List Event} {ev : Event}

/-- The body and action share both endpoints. The suffix resumes from
that action's return with exactly this occurrence added to the history. -/
theorem Native.at_syscall (run : Native seed w x m rd wr s es y)
    (hit : es = pre ++ ev :: post) (cmd : ev.command = 4) :
    ∃ pc ip caller u t r reply v resumed,
      address seed 20 = some (imageBase+pc) ∧
      HostPort.Realized seed w service (impl seed w) [] pc x (ip+31) caller pre ∧
      HostPort.Action seed w service pre ev ip caller u 0x2ef v resumed ∧
      ev = HostedFile.sys t r ∧
      HostPort.Raw.Run seed w t r ip u reply v ∧
      HostPort.Realized seed w service (impl seed w) (pre ++ [ev]) (ip+40) resumed returnIP y post ∧
      r.rc = ev.after 9987 ∧ AtSyscall w ev (HostPort.Raw.atSyscall u t) reply v ∧
      ∀ {a bs}, HostPath.prepare m = some (a,bs) →
        Buffers w ev (HostPort.Raw.atSyscall u t) a bs wr := by
  have occurs : ev ∈ es := hit.symm ▸ List.mem_append_right _ (.head _)
  obtain ⟨pc,slot,trace⟩ := run.implemented
  rw [hit] at trace
  obtain ⟨ip,caller,u,exit,v,resumed,before,act,body,after⟩ := trace.at_event
  rw [List.nil_append] at act after
  cases body with
  | transfer copy => omega
  | syscall raw =>
    have live := AtSyscall.of_run raw
    exact ⟨_,_,_,_,_,_,_,_,_,slot,before,act,rfl,raw,after,rfl,live,live.buffers run.post occurs⟩

end ProofGate.FileSlot
end FormLang.Stage2
