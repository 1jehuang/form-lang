import FormLang.Stage2.HostedFileActions

/-!
# Slot 20: the syscall observations for one invocation

These are raw bounded packets, not branch decisions. Only the reached prefix
of each phase is used. Even a successful stat does not stipulate a file type,
a successful `pread` does not stipulate agreement, and a returned close of the
parent does not say whether a rename took place. Transfers have no packet:
the words of their input and output are related by `transfer`.
-/
namespace FormLang.Stage2.HostedFile
open HostPort
open Artifact (Bytes)

structure ReadReplies where
  entry : Reply
  openRead : Reply
  descriptor : Reply
  input : Reply
  close : Reply

structure OpenReplies where
  directory : Reply
  prior : Reply
  random : Reply
  create : Reply
  initial : Reply

structure DataReplies where
  write : Reply
  chmod : Reply
  sync : Reply
  after : Reply
  pread : Reply

structure CommitReplies where
  sibling : Reply
  target : Reply
  rename : Reply

/-- There is just one close of the staging fd, on the normal path *or*
while aborting. The second sibling lookup is reserved for cleanup. -/
structure CleanReplies where
  close : Reply
  inspect : Reply
  unlink : Reply
  release : Reply

structure WriteReplies where
  opening : OpenReplies
  data : DataReplies
  commit : CommitReplies
  clean : CleanReplies

def writeMode (n : Nat) : HostFile.Mode :=
  if n = 3 then .regular else if n = 4 then .executable else .exclusive

def Measured (s : St) : Prop :=
  HostPacking.measure (s.regs R.data) (s.regs R.size) (s.regs R.width) =
    some ⟨s.regs R.count, s.regs R.last⟩

/-- A frame at every command entry, not just at phase boundaries. -/
structure Keeps (s t : St) (es : List Event) (i : Nat) : Prop where
  frame : t.mem i = s.mem i
  before : ∀ e ∈ es, e.before i = s.mem i

namespace Keeps
variable {s t u : St} {es fs : List Event} {i : Nat}

theorem silent (eq : t.mem i = s.mem i) : Keeps s t [] i := ⟨eq,by simp⟩

theorem trans (first : Keeps s t es i) (next : Keeps t u fs i) : Keeps s u (es ++ fs) i := by
  refine ⟨next.frame.trans first.frame, fun e he => ?_⟩
  rcases List.mem_append.mp he with h | h
  · exact first.before e h
  · exact (next.before e h).trans first.frame

end Keeps

/-- The high bytes of a partial final qword need not have been zero.
Reconstruct the entire affected sequence, including the untouched suffix. -/
theorem octets_putBytes (m : Mem) (a : Nat) (bs : Bytes) :
    let n := (bs.length+7)/8
    octets (putBytes m a bs) a n = bs ++ (octets m a n).drop bs.length := by
  let n := (bs.length+7)/8
  let wire := bs ++ (octets m a n).drop bs.length
  have len : wire.length = 8*n := by
    rw [show wire = _ from rfl, List.length_append, List.length_drop, octets_length]
    unfold n; omega
  have stored := place_cells m a (HostPacking.unpack 8 wire n)
  rw [LinuxPack.unpack_length] at stored
  change LinuxPack.wire 8 (HostPath.cells (place m a (HostPacking.unpack 8 wire n)) a n) = wire
  rw [stored]
  exact (HostPacking.pack_exact.mp (HostPacking.pack_unpack (by decide) len)).2.2.symm

theorem bytes_putBytes (m : Mem) (a : Nat) (bs : Bytes) :
    bytes (putBytes m a bs) a bs.length = bs := by
  rw [bytes,octets_putBytes,List.take_left]

end FormLang.Stage2.HostedFile
