import FormLang.Stage2.ProofStable
import FormLang.Stage2.LinuxFileWrite

/-! Observations of an opened regular descriptor at `input_fd`. The read
count (or errno) and close status come from the returning register files,
not from a supplied guard, payload or accepted transcript. As in LinuxFile,
we cut at command entry, SYSCALL and RET. The OS supplies the mappings and
private memory effects. Command 6 is interpreted by `HostPacking.unpack`.
No execution of the metadata checks or of the caller between commands. -/
namespace FormLang.Stage2.ProofInbox
open Backend.X64 LinuxPort LinuxFile
open NativeFileProtocol (Identity)

structure ReadPort where
  entry : Identity
  descriptor : Identity
  size : Nat
  contents : Artifact.Bytes
  fd : Nat
  frame : Nat
  x : XSt
  r : Reply
  c : Reply
  before : Window r.frame 10000000
  after : Window c.frame 10000000

namespace ReadPort

/-- Decode Linux -4095 through -1. In particular zero is not an error. -/
def err (p : ReadPort) : Option (Fin 4095) :=
  if h : 2^64 - 4095 ≤ p.r.x.r 0 then some ⟨2^64 - 1 - p.r.x.r 0,by omega⟩ else none

/-- On a non-error read the delivered prefix length itself is a valid
`HostFile.Read.limit`. This is independent of the caller's file size cap. -/
def read (p : ReadPort) : HostFile.Read :=
  ⟨p.entry,p.descriptor,p.size,p.contents,p.r.x.r 0,p.c.x.r 0 == 0⟩

def report (p : ReadPort) : Option HostFile.Read :=
  if p.err = none then some p.read else none

structure Regular (p : ReadPort) : Prop where
  same : p.descriptor = p.entry
  stable : p.contents.length = p.size

/-- Trusted command entry and honest Linux replies for one *reached* site.
A read from offset zero may deliver any prefix, even the empty prefix.
On error there is no copied-byte obligation. Only successful close after a
non-error read needs to preserve the returned private words. -/
structure OS (p : ReadPort) : Prop where
  fd : p.fd ≤ 2147483647
  hit : Hit p.frame false p.x.m
  word : p.r.x.r 0 < 2^64
  count : p.err = none → p.r.x.r 0 ≤ p.size
  copied : p.err = none → (p.before.octets p.r.x (p.size / 8)).take (p.r.x.r 0) =
    p.contents.take (p.r.x.r 0)
  kept : p.err = none → p.c.x.r 0 = 0 → p.after.words p.c.x (p.size / 8) =
    p.before.words p.r.x (p.size / 8)

def success (p : ReadPort) : Prop :=
  p.err = none ∧ p.r.x.r 0 = p.size ∧ p.c.x.r 0 = 0

def payload (p : ReadPort) (z : XSt) : Artifact.Bytes :=
  (p.after.octets z (p.size / 8)).take p.size

def result (p : ReadPort) (u z : XSt) : Option (List Nat) :=
  inputResult p.r.frame p.c.frame p.fd p.size 1 ⟨p.size,p.size / 8⟩ u z p.after

/-- Both commands run even for a short transfer or errno. The second
command starts from the first command's actual post-store state. -/
structure Execution (p : ReadPort) (d m : Nat) (u z : XSt) : Prop where
  regular : p.Regular
  os : p.OS
  within : p.size ≤ m
  cap : m ≤ 8388608
  span : HostPacking.measure d p.size 1 = some ⟨p.size,p.size / 8⟩
  steps : WithClose p.frame p.x .input p.fd p.size p.r p.c u z

variable {p : ReadPort} {u z : XSt} {d m : Nat}

theorem run (regular : p.Regular) (os : p.OS) (within : p.size ≤ m)
    (low : 100000 ≤ d) (high : d < 10000000) (space : d + m ≤ 10000000)
    (cap : m ≤ 8388608) : ∃ u z, p.Execution d m u z := by
  obtain ⟨u,z,steps⟩ := run_close os.hit .input p.fd p.size p.r p.c
  exact ⟨u,z,regular,os,within,cap,HostPacking.measure_exact.mpr
    ⟨by omega,Or.inl rfl,low,high,by dsimp; omega,by simp,rfl⟩,steps⟩

private theorem prefix_read (os : p.OS) (ok : p.err = none) :
    probe p.read = p.contents.take (p.r.x.r 0) := by
  have count := os.count ok
  simp only [probe,read,Nat.min_eq_right (show p.r.x.r 0 ≤ p.size + 1 by omega)]

private theorem returned_read (regular : p.Regular) (os : p.OS) :
    p.r.x.r 0 = returned p.err (probe p.read).length := by
  cases h : p.err with
  | none =>
    have count := os.count h
    rw [prefix_read os h,List.length_take,regular.stable,returned,Nat.min_eq_left count]
  | some e =>
    unfold err at h
    split at h <;> try contradiction
    cases h
    have := os.word
    simp only [returned]; omega

/-- Discharge the private RAM contract at the actual close preparation.
The command slots never alias the input buffer. -/
theorem Execution.readOS (h : p.Execution d m u z) :
    ReadOS p.read p.fd (p.size / 8) p.err p.r p.c u p.before p.after := by
  refine ⟨returned_read h.regular h.os,?_,rfl,?_⟩
  · intro ok
    have count := h.os.count ok
    rw [prefix_read h.os ok,List.length_take,h.regular.stable,Nat.min_eq_left count]
    exact h.os.copied ok
  · intro ok closed
    have room : p.size / 8 < 2000000 := (HostPacking.measure_room h.span).2
    have prep := p.before.words_frame (x := u) (y := prepare p.r.frame u .close p.fd p.size)
      room fun _ other => prepare_frame other _ _ _ _
    change p.after.words p.c.x _ = p.before.words (prepare _ _ _ _ p.size) _
    rw [prep,p.before.words_return room (h.steps.outcomes h.os.hit).1]
    exact h.os.kept ok (beq_iff_eq.mp closed)

theorem Execution.refines (h : p.Execution d m u z) :
    p.result u z = p.report.bind (HostFile.read d m 1) := by
  have eq := read_refines (o := p.read) (s := ⟨p.size,p.size / 8⟩) (width := 1)
    h.os.hit h.steps h.readOS h.within h.cap h.span h.regular.same h.regular.stable
  unfold report
  exact eq.trans (by split <;> rfl)

private theorem success_iff (os : p.OS) :
    p.err = none ∧ p.read.size ≤ p.read.limit ∧ p.read.closed ↔ p.success := by
  simp only [success,read,beq_iff_eq]
  exact and_congr_right fun ok => and_congr_left' ⟨fun h => Nat.le_antisymm (os.count ok) h,
    fun h => Nat.le_of_eq h.symm⟩

theorem Execution.exact (h : p.Execution d m u z) :
    (p.result u z).isSome = true ↔ p.success := by
  apply Iff.trans _ (success_iff h.os)
  exact input_exact (o := p.read) (s := ⟨p.size,p.size / 8⟩) (width := 1) (after := p.after)
    h.os.hit h.steps h.readOS.count h.readOS.closed (Nat.le_trans h.within h.cap) h.regular.stable

/-- These are bytes in the post-close physical window, not bytes from an
independent ideal observation. The count never includes the extra probe. -/
theorem Execution.delivered {src} (h : p.Execution d m u z) (got : p.result u z = some src) :
    p.success ∧ HostPacking.pack 1 src = some p.contents ∧ p.payload z = p.contents := by
  have ok := h.exact.mp (by rw [got]; rfl)
  obtain ⟨cells,got',packed⟩ := (input_packed (o := p.read) (s := ⟨p.size,p.size / 8⟩) (width := 1)
    h.os.hit h.steps h.readOS h.within h.cap h.span h.regular.same h.regular.stable).mpr
    ((success_iff h.os).mpr ok)
  cases Option.some.inj (got.symm.trans got')
  refine ⟨ok,packed,?_⟩
  have room : p.size / 8 < 2000000 := (HostPacking.measure_room h.span).2
  have copied := h.os.copied ok.1
  rw [ok.2.1,List.take_of_length_le (Nat.le_of_eq h.regular.stable)] at copied
  rw [payload,Window.octets,p.after.words_return room (h.steps.outcomes h.os.hit).2,
    h.os.kept ok.1 ok.2.2]
  exact copied

/-- Even a short read takes the close path. Failure produces no caller
cells, regardless of the scratch bytes remaining after the close. -/
theorem Execution.reject (h : p.Execution d m u z)
    (bad : p.err ≠ none ∨ p.r.x.r 0 < p.size ∨ p.c.x.r 0 ≠ 0) : p.result u z = none := by
  apply Option.eq_none_iff_forall_ne_some.mpr
  intro src got
  obtain ⟨ok,full,closed⟩ := h.exact.mp (by rw [got]; rfl)
  rcases bad with bad | short | bad
  · exact bad ok
  · exact (Nat.ne_of_lt short) full
  · exact bad closed

end ReadPort

/-- `none` allows unsuccessful lookup/open, metadata rejection, or no call
at all. An opened port need not have a successful read or close. -/
abbrev ReadEnv := Path → Option ReadPort

def observations (env : ReadEnv) : Observations := fun q => (env q).bind ReadPort.report

end FormLang.Stage2.ProofInbox
