import FormLang.Stage2.LinuxFileCalls
import FormLang.Stage2.HostPacking

/-! Physical observations of the two private `files.form` buffers. The OS
supplies the mapping of each accessed virtual scratch word, not necessarily
an identity map or the same map across a syscall. Command slots must not
alias those words. No scratch translation, packing instruction or zeroing
loop is executed here. The only changes to scratch *inside* the command-4
path can come from the supplied kernel reply. -/
namespace FormLang.Stage2.LinuxFile
open Backend.X64 LinuxPort
open Artifact (Bytes)

/-- The physical address function is applied to virtual *byte* addresses. -/
structure Window (frame base : Nat) where
  phys : Nat → Nat
  apart : ∀ p < 2000000, Outside frame (phys (addr (base + p)))

namespace Window
variable {f base : Nat}

def cell (w : Window f base) (x : XSt) (p : Nat) : Nat :=
  x.m.mem (w.phys (addr (base + p)))

def words (w : Window f base) (x : XSt) (last : Nat) : List Nat :=
  (List.range (last + 1)).map (w.cell x)

def octets (w : Window f base) (x : XSt) (last : Nat) : Bytes :=
  (w.words x last).flatMap (Backend.Rv64.le · 8)

/-- Physical 64-bit words holding this payload, including the remainder of
word `last` (all eight bytes for aligned and empty payloads). -/
def Padded (w : Window f base) (x : XSt) (last : Nat) (bs : Bytes) : Prop :=
  HostPacking.pack 8 (w.words x last) = some (HostPacking.pad bs)

theorem Padded.payload {w : Window f base} {x last bs} (h : w.Padded x last bs) :
    (w.octets x last).take bs.length = bs := by
  rw [octets, ← (HostPacking.pack_exact.mp h).2.2, HostPacking.pad, List.take_left]

/-- A successful copy of the bytes and a separately preserved zero tail
suffice. Neither premise compares the two windows. -/
theorem padded_of_copy {w : Window f base} {x last bs}
    (fits : ∀ v ∈ w.words x last, v < 2^64)
    (copied : (w.octets x last).take bs.length = bs)
    (tail : (w.octets x last).drop bs.length = List.replicate (8 - bs.length % 8) 0) :
    w.Padded x last bs := by
  refine HostPacking.pack_exact.mpr ⟨by decide, fits, ?_⟩
  change HostPacking.pad bs = w.octets x last
  rw [← List.take_append_drop bs.length (w.octets x last), copied, tail, HostPacking.pad]

theorem words_frame (w : Window f base) {x y : XSt} {last}
    (room : last < 2000000) (eq : ∀ a, Outside f a → y.m.mem a = x.m.mem a) :
    w.words y last = w.words x last := by
  apply List.map_congr_left
  intro p hp
  rw [List.mem_range] at hp
  exact eq _ (w.apart p (by omega))

theorem words_return (w : Window f base) {reply z last} (room : last < 2000000)
    (out : Outcome f reply z) : w.words z last = w.words reply last :=
  w.words_frame room fun a other => out.frame a (other 9987 (by decide) (by decide))

end Window

/-- Word zero is always compared. `last` itself is included. -/
def scan {f} (left : Window f 10000000) (right : Window f 12000000) (x : XSt) (last : Nat) : Bool :=
  (List.range (last + 1)).all fun p => left.cell x p == right.cell x p

/-- Derive equality from the actual physical word tests. The lengths are
checked separately, since zero padding alone can hide a trailing NUL. -/
theorem scan_exact {f} {left : Window f 10000000} {right : Window f 12000000}
    {x last a b} (pa : left.Padded x last a) (pb : right.Padded x last b)
    (len : a.length = b.length) : scan left right x last = true ↔ a = b := by
  have tests : scan left right x last = true ↔ left.words x last = right.words x last := by
    simp only [scan, List.all_eq_true, beq_iff_eq, Window.words, List.map_inj_left]
  rw [tests]
  constructor
  · intro eq
    have la := pa.payload
    rw [Window.octets, eq, len] at la
    exact la.symm.trans pb.payload
  · rintro rfl
    have wa := HostPacking.unpack_pack pa
    have wb := HostPacking.unpack_pack pb
    simp only [Window.words, List.length_map, List.length_range] at wa wb
    exact wa.symm.trans wb

/-- In particular the syscall sees the source passed by the host, not a
changed or aliased command slot. Bytes past the count are not requested. -/
theorem write_handoff {x : XSt} {f} {w : Window f 10000000} {data width s bs}
    (entry : Hit f false x.m) (span : HostPacking.measure data bs.length width = some s)
    (packed : w.Padded x s.last bs) (fd : Nat) :
    ∃ u, Steps 0x180 (prepare f x .write fd bs.length) 0x2e9 u [] 14 ∧
      fetch 0x2e9 = some (.syscall, 2) ∧ args u = call f x fd bs.length .write ∧
      (w.octets u s.last).take (args u).arg3 = bs := by
  obtain ⟨u, pre, atSys, regs, _, frame⟩ := enter entry .write fd bs.length
  refine ⟨u, pre, atSys, regs, ?_⟩
  rw [regs, Window.octets, w.words_frame (HostPacking.measure_room span).2 frame]
  exact packed.payload

end FormLang.Stage2.LinuxFile
