import FormLang.Stage2.ProofFileReadTraceOrder
import FormLang.Stage2.ProofFilePread
import FormLang.Stage2.HostedFileIngress

/-!
# A reached input syscall in the translated machine

Index the command-4 subsequence, retaining the original unfiltered split
and the same two slot-20 endpoints. The observations below use the input to
0F 05 and the return *before* MOV [RBX+56],RAX. The kernel packet itself
remains external, even when the observed status is zero.
-/
namespace FormLang.Stage2.ProofGate.FileSlot
open Artifact (Bytes)
open HostPort HostedFile
open HostedFile.Journal (AtSyscall physicalByte_checked physicalByte_eq_bytes)
open HostPath (Parts)
open LinuxExec (State returnIP)
open LinuxSeed (address imageBase hostWords)
open LinuxPort (addr)

/-- The history counts only syscalls for the index, but keeps every
interleaved pack and unpack in the realized prefix and suffix. -/
structure ReadAt (seed : Bytes) (w : Window) (x : State) (es : List Event) (y : State)
    (a : Parts) (i : Nat) (p : Read.Packet) (u reply : State) : Prop where
  execution : ∃ pre post pc ip caller entry t r stored resumed,
    let e := sys t r
    es = pre ++ e :: post ∧ (pre.filterMap Read.packet).length = i ∧ Read.packet e = some p ∧
    address seed 20 = some (imageBase+pc) ∧
    HostPort.Realized seed w service (impl seed w) [] pc x (ip+31) caller pre ∧
    HostPort.Action seed w service pre e ip caller entry 0x2ef stored resumed ∧
    Raw.Run seed w t r ip entry reply stored ∧ u = Raw.atSyscall entry t ∧
    AtSyscall w e u reply stored ∧
    HostPort.Realized seed w service (impl seed w) (pre ++ [e]) (ip+40) resumed returnIP y post
  capture : Read.capture (Raw.args u) (reply.reg .rax).toNat (mem w reply) = p
  name : bytes (mem w u) 51000 (a.raw.length+1) = a.raw ++ [0]
  clean : 0 ∉ a.raw
  bound : a.raw.length+1 ≤ 4096

variable {seed bs : Bytes} {w : Window} {x y u reply : State} {es : List Event}
  {m : Mem} {a : Parts} {rd : ReadReplies} {wr : WriteReplies} {s : St}
  {i j : Nat} {p : Read.Packet}

private theorem split_packet (hit : (es.filterMap Read.packet)[i]? = some p) :
    ∃ pre e post, es = pre ++ e :: post ∧ (pre.filterMap Read.packet).length = i ∧
      Read.packet e = some p := by
  induction es generalizing i with
  | nil => simp at hit
  | cons e es ih =>
    cases selected : Read.packet e with
    | none =>
      rw [List.filterMap_cons,selected] at hit
      obtain ⟨pre,v,post,rfl,idx,one⟩ := ih hit
      exact ⟨e :: pre,v,post,rfl,by rw [List.filterMap_cons,selected]; exact idx,one⟩
    | some q =>
      rw [List.filterMap_cons,selected] at hit
      cases i with
      | zero => exact ⟨[],e,es,rfl,rfl,selected.trans hit⟩
      | succ i =>
        obtain ⟨pre,v,post,rfl,idx,one⟩ := ih (i := i) hit
        exact ⟨e :: pre,v,post,rfl,by simp only [List.filterMap_cons,selected,List.length_cons,idx],one⟩

private theorem raw_capture {t : St} {r : HostedFile.Reply} {ip : Nat} {entry stored : State}
    (run : Raw.Run seed w t r ip entry reply stored)
    (live : AtSyscall w (sys t r) (Raw.atSyscall entry t) reply stored)
    (hit : Read.packet (sys t r) = some p) :
    Read.capture (Raw.args (Raw.atSyscall entry t)) (reply.reg .rax).toNat (mem w reply) = p := by
  rw [Read.packet,ite_eq_left live.command] at hit
  rw [live.args,live.reply_rax,← Option.some.inj hit]
  apply congrArg (Read.Packet.mk _ _ _)
  apply Read.image_eq
  intro k hk away
  change mem w reply k = if k = 9987 then r.rc else HostedFile.kernel (sys t r).before r k
  rw [ite_eq_right away]
  exact run.packet.mapped (m := (sys t r).before) live.ram k hk

theorem Native.readAt (run : Native seed w x m rd wr s es y) (req : HostPath.request m = some a)
    (reading : m 50000 ≤ 2) (hit : (Read.schedule m rd)[i]? = some p) :
    ∃ u reply, ReadAt seed w x es y a i p u reply := by
  rw [← Read.order run.post req reading] at hit
  obtain ⟨pre,e,post,split,idx,one⟩ := split_packet hit
  have cmd : e.command = 4 := by
    unfold Read.packet at one
    split at one
    · assumption
    · contradiction
  have occurs : e ∈ es := split.symm ▸ List.mem_append_right _ (.head _)
  have path := run.post.paths a req e occurs cmd
  rw [HostedFile.Paths,ite_eq_left reading] at path
  obtain ⟨clean,_,_,bound,_⟩ := (HostPath.request_exact.mp req).2.packed_bounds
  obtain ⟨pc,ip,caller,entry,t,r,reply,stored,resumed,slot,before,act,rfl,raw,after,_,live,_⟩ :=
    run.at_syscall split cmd
  refine ⟨_,_,⟨pre,post,pc,ip,caller,entry,t,r,stored,resumed,split,idx,one,slot,before,
    act,raw,rfl,live,after⟩,raw_capture raw live one,?_,clean,bound⟩
  exact (live.read_bytes (by unfold hostWords; omega)).trans path

/-- Word projection alone does not assume adjacent physical addresses.
Resolve the actual byte at the virtual pointer plus the byte offset. -/
theorem mapped_byte {base n : Nat} (fit : base + (n+7)/8 ≤ hostWords)
    (obs : bytes (mem w u) base n = bs) (hj : j < bs.length) :
    ∃ z, Hardware.MemoryAccess.check w.env .read (addr base+j) = .ok z ∧
      Hardware.MemoryAccess.check w.env .write (addr base+j) = .ok z ∧ u.mem z = bs[j] := by
  have len : bs.length = n := by rw [← obs,HostedFile.bytes_length]
  obtain ⟨z,load,store,same⟩ := physicalByte_checked (base := base) (i := j) w (by omega)
  refine ⟨z,load,store,?_⟩
  have got := physicalByte_eq_bytes (w := w) (ram := u.mem) (m := mem w u)
    (fun _ _ => rfl) fit j (by omega)
  apply Option.some.inj
  rw [← same u.mem,got,← List.getElem?_eq_getElem,obs,List.getElem?_eq_getElem hj]

namespace ReadAt
variable (h : ReadAt seed w x es y a i p u reply)
include h

theorem name_byte (hj : j < (a.raw ++ [0]).length) :
    ∃ z, Hardware.MemoryAccess.check w.env .read (addr 51000+j) = .ok z ∧
      u.mem z = (a.raw ++ [0])[j] := by
  have cap := h.bound
  obtain ⟨z,load,_,eq⟩ := mapped_byte (by unfold hostWords; omega) h.name hj
  exact ⟨z,load,eq⟩

theorem number : (Raw.args u).number = p.number := congrArg Read.Packet.number h.capture

theorem args : Read.used (Raw.args u) = p.args := congrArg Read.Packet.args h.capture

theorem rc : (reply.reg .rax).toNat = p.rc := congrArg Read.Packet.rc h.capture

/-- Device, inode, low mode bits and size are observations of this very
kernel return, not taken from a later stat reusing the same scratch. -/
theorem stat {f : LinuxMetadata.Fields} (hit : p.image = .stat f) :
    (reply.reg .rax).toNat = 0 ∧ Read.fields (mem w reply) = f := by
  have eq := (congrArg Read.Packet.image h.capture).trans hit
  simp only [Read.capture,Read.image] at eq
  split at eq
  · split at eq <;> contradiction
  · split at eq
    · rename_i success
      exact ⟨success.2,Read.Image.stat.inj eq⟩
    · contradiction

theorem buffer (hit : p.image = .buffer bs) :
    bytes (mem w reply) 10000000 p.rc = bs ∧ p.rc ≤ 8388609 := by
  have eq := (congrArg Read.Packet.image h.capture).trans hit
  simp only [Read.capture,Read.image] at eq
  rw [← h.rc]
  split at eq
  · split at eq
    · rename_i fit
      exact ⟨Read.Image.buffer.inj eq,Nat.le_trans fit.1 fit.2⟩
    · contradiction
  · split at eq <;> contradiction

/-- This also covers bounded short and one-byte-overrun replies, before
testing the exact count or the close status. -/
theorem buffer_byte (hit : p.image = .buffer bs) (hj : j < bs.length) :
    ∃ z, Hardware.MemoryAccess.check w.env .write (addr 10000000+j) = .ok z ∧ reply.mem z = bs[j] := by
  obtain ⟨obs,cap⟩ := h.buffer hit
  obtain ⟨z,_,store,eq⟩ := mapped_byte (by unfold hostWords; omega) obs hj
  exact ⟨z,store,eq⟩

end ReadAt
end FormLang.Stage2.ProofGate.FileSlot
