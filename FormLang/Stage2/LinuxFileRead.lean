import FormLang.Stage2.LinuxFileMemory
import FormLang.Stage2.HostFile

/-! Read and close from `input_fd` after the stat and span guards. We
compose command fragments at the source boundary, not by executing RET,
the caller, or the next CALL. The intervening tests and Form registers are
modeled at source level. We assume a stable regular descriptor at offset
zero, faithful OS replies (`ReadOS`), private memory, and command 6's
little-endian unpacking. Short transfers, errors (even at size zero) and
failed closes need no output bytes in the caller's data window. -/
namespace FormLang.Stage2.LinuxFile
open Backend.X64 LinuxPort
open Artifact (Bytes)

/-- A returning syscall's post-kernel snapshot, with *arbitrary* RAX. -/
structure Reply where
  frame : Nat
  x : XSt
  hit : Hit frame true x.m

/-- Both `read_error` and `abort_stage` close the descriptor. The close
starts from the actual preceding command result, not a fresh command page. -/
def WithClose (f : Nat) (x : XSt) (k : Site) (fd size : Nat) (r c : Reply) (u z : XSt) : Prop :=
  Ran f x k fd size r.x u ∧ Ran r.frame u .close fd size c.x z

theorem run_close {f} {x : XSt} (entry : Hit f false x.m) (k fd size r c) :
    ∃ u z, WithClose f x k fd size r c u z := by
  obtain ⟨u, transfer, out⟩ := run entry r.hit k fd size
  obtain ⟨z, close, _⟩ := run out.ready.read c.hit .close fd size
  exact ⟨u, z, transfer, close⟩

theorem WithClose.outcomes {f x k fd size r c u z} (steps : WithClose f x k fd size r c u z)
    (entry : Hit f false x.m) : Outcome r.frame r.x u ∧ Outcome c.frame c.x z := by
  have first := steps.1.outcome entry r.hit
  exact ⟨first, steps.2.outcome first.ready.read c.hit⟩

/-- The actual comparison uses the saved word even if the kernel remapped
it. No restriction on the count is needed to exclude short or long replies. -/
theorem Outcome.count_iff {g reply z err n size} (out : Outcome g reply z)
    (cap : size ≤ 8388608) (rax : reply.r 0 = returned err n)
    (k : Site) (transfer : expected k = .size) (fd : Nat) :
    passes g z k fd size = true ↔ err = none ∧ n = size := by
  rw [out.passes_iff, rax, transfer, Value.eval, returned_exact cap]

def probe (o : HostFile.Read) : Bytes := o.contents.take (min (o.size + 1) o.limit)

/-- The probe detects a suffix only if the kernel delivers the extra byte.
An exact short transfer from a longer file cannot replace the stat guard. -/
theorem probe_exact (o : HostFile.Read) : (probe o).length = o.size ↔
    (o.contents.length = o.size ∧ o.size ≤ o.limit) ∨
    (o.size ≤ o.contents.length ∧ o.limit = o.size) := by
  rw [probe, List.length_take]; omega

/-- No padding is assumed on the input path. A non-error read supplies the
prefix and reports its length. A successful close leaves the private words
unchanged from its own entry snapshot. `closed` records only the raw Linux
zero return, independently of the preceding count. -/
structure ReadOS (o : HostFile.Read) (fd last : Nat) (err : Option (Fin 4095))
    (r c : Reply) (u : XSt) (before : Window r.frame 10000000)
    (after : Window c.frame 10000000) : Prop where
  count : r.x.r 0 = returned err (probe o).length
  copied : err = none → (before.octets r.x last).take (probe o).length = probe o
  closed : (c.x.r 0 == 0) = o.closed
  kept : err = none → o.closed → after.words c.x last =
    before.words (prepare r.frame u .close fd o.size) last

/-- Only use the post-close bytes after *both* guards. Zero cells unpack
as `[]` without looking at any payload. -/
def inputResult (g h fd size width : Nat) (s : HostPacking.Span) (u z : XSt)
    (after : Window h 10000000) : Option (List Nat) :=
  if passes g u .input fd size && passes h z .close fd size then
    some (HostPacking.unpack width ((after.octets z s.last).take size) s.count)
  else none

/-- Exact success criterion for every paired execution, with errors
separate from zero-length reads. Only the descriptor length, not a full
read or a successful close, is required here. -/
theorem input_exact {f} {x : XSt} {o : HostFile.Read} {fd r c u z width s err after}
    (entry : Hit f false x.m) (steps : WithClose f x .input fd o.size r c u z)
    (count : r.x.r 0 = returned err (probe o).length) (status : (c.x.r 0 == 0) = o.closed)
    (cap : o.size ≤ 8388608)
    (stable : o.contents.length = o.size) :
    (inputResult r.frame c.frame fd o.size width s u z after).isSome = true ↔
      err = none ∧ o.size ≤ o.limit ∧ o.closed := by
  obtain ⟨rd, cl⟩ := steps.outcomes entry
  have full : (probe o).length = o.size ↔ o.size ≤ o.limit := by
    rw [probe_exact]; omega
  have closed : passes c.frame z .close fd o.size = o.closed := by
    rw [passes, cl.result, expected, Value.eval, status]
  simp only [inputResult, Bool.and_eq_true, rd.count_iff cap count .input rfl fd,
    full, closed, and_assoc]
  split
  · exact iff_of_true rfl (by assumption)
  · exact iff_of_false (by decide) (by assumption)

/-- At the reached read site the HostFile result is exactly the unpacking
of the bytes from the command trace. Transport errors correspond to `none`,
not to a fabricated successful `HostFile.Read` with limit zero. -/
theorem read_refines {f} {x : XSt} {fd o r c u z data maxSize width s err before after}
    (entry : Hit f false x.m) (steps : WithClose f x .input fd o.size r c u z)
    (os : ReadOS o fd s.last err r c u before after)
    (within : o.size ≤ maxSize) (cap : maxSize ≤ 8388608)
    (span : HostPacking.measure data o.size width = some s)
    (same : o.descriptor = o.entry) (stable : o.contents.length = o.size) :
    inputResult r.frame c.frame fd o.size width s u z after =
      if err = none then HostFile.read data maxSize width o else none := by
  obtain ⟨rd, cl⟩ := steps.outcomes entry
  have room := (HostPacking.measure_room span).2
  have closed : passes c.frame z .close fd o.size = o.closed := by
    rw [passes, cl.result, expected, Value.eval, os.closed]
  have guard := rd.count_iff (Nat.le_trans within cap) os.count .input rfl fd
  have allowed : ¬(maxSize > 8388608 ∨ o.size > maxSize) := by omega
  have probed : o.contents.take (min (o.size + 1) o.limit) = probe o := rfl
  simp only [inputResult, Bool.and_eq_true, guard, closed, HostFile.read, allowed,
    ite_false, Option.bind_eq_bind, span, Option.bind_some, same, stable, ne_eq,
    not_true_eq_false, or_self, probed]
  by_cases ok : err = none
  · simp only [ok, true_and, ite_true]
    split
    · rename_i full
      have bytes := os.copied ok
      rw [full.1] at bytes
      have prep := before.words_frame (x := u) (y := prepare r.frame u .close fd o.size)
        room fun _ other => prepare_frame other _ _ _ _
      rw [Window.octets, after.words_return room cl, os.kept ok full.2, prep,
        before.words_return room rd, ← Window.octets, bytes]
    · rfl
  · simp [ok]

/-- The guarded, post-close caller cells repack to the *entire* descriptor
snapshot exactly on the full, non-error path with a successful close. -/
theorem input_packed {f} {x : XSt} {fd o r c u z data maxSize width s err before after}
    (entry : Hit f false x.m) (steps : WithClose f x .input fd o.size r c u z)
    (os : ReadOS o fd s.last err r c u before after)
    (within : o.size ≤ maxSize) (cap : maxSize ≤ 8388608)
    (span : HostPacking.measure data o.size width = some s)
    (same : o.descriptor = o.entry) (stable : o.contents.length = o.size) :
    (∃ cells, inputResult r.frame c.frame fd o.size width s u z after = some cells ∧
      HostPacking.pack width cells = some o.contents) ↔
      err = none ∧ o.size ≤ o.limit ∧ o.closed := by
  rw [← input_exact (width := width) (s := s) (after := after) entry steps os.count os.closed
    (Nat.le_trans within cap) stable]
  cases h : inputResult r.frame c.frame fd o.size width s u z after with
  | none => simp
  | some cells =>
    rw [read_refines entry steps os within cap span same stable] at h
    split at h <;> try contradiction
    obtain ⟨_, _, _, _, _, packed⟩ := HostFile.read_exact h
    exact iff_of_true ⟨cells, rfl, packed⟩ rfl

end FormLang.Stage2.LinuxFile
