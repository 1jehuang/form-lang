import FormLang.Simd.VectorMixedPath

/-!
# Execution of both packed mixed outputs

* `emission_correct` starts with `VectorPlan.Valid` and the existing
  byte-level `VectorPlan.Emission`. `emit` constructs both from static
  legality, with no assumed compiler output or branch correspondence.
* `Correct.simulate` covers any finite prefix of compact execution. Both
  machines fetch from the very same two byte strings throughout. Every
  source step costs at least one native step, even on a self edge.
* `Correct.halt` transports every successful terminal path, without a
  separate safety premise. `Correct.reflect` and `Correct.halt_iff` work
  backwards without assuming source termination, under `ScalarRAM`.
* `Correct.fault_after` classifies failure after any normal prefix. An
  invalid vector span reaches EBREAK, a missing word the actual memory
  instruction. An *unguarded* scalar address outside RAM (including UART
  or XLEN wrap in address calculation) is not covered by the converse.

The model assumes stable instruction fetch, no interference, `VectorPatch`
configuration and its active-lane RV64V 1.0 projection, the scalar RV64I
subset and the stated GP-relative RAM projection. Neither physical memory
coherence, ELF boot, fault delivery, timing nor execution of the guest
patcher follows from these results. The mixed word semantics is separate
from the natural arithmetic of `Isa.MSt`.
-/
namespace FormLang.Simd.VectorMixed
open Relocation VectorPatch Stage2

/-- A contract over only the original mixed program and the two published
byte strings. There is no scalar skeleton, label table or row-position
argument to either of the two transition functions. -/
structure Correct (p : List Row) (image body : Artifact.Bytes) : Prop where
  lengths : image.length = 32*p.length ∧ body.length = 4*(offset p p.length + 1)
  site : ∀ {i}, i < p.length → ∃ r, fetchRow (unpack 8 image) i = some r ∧ Site p (unpack 4 body) i r
  terminal : fetchRow (unpack 8 image) p.length = none ∧
    fetch (unpack 4 body) (offset p p.length) = some (.rv .ecall)
  simulate : ∀ {e i s j out n}, i ≤ p.length → Entry e i s →
    Path (source (unpack 8 image)) i (observe s) j out n →
    j ≤ p.length ∧ (0 < n → 0 < j) ∧ ∃ t k, n ≤ k ∧
      Path (native e (unpack 4 body)) (offset p i) s (offset p j) t k ∧ Entry e j t ∧ observe t = out
  fault : ∀ {e i s}, Entry e i s → i < p.length →
    (∀ r, fetchRow (unpack 8 image) i = some r → Addressed (observe s) r) →
    source (unpack 8 image) i (observe s) = none →
    ∃ r, fetchRow (unpack 8 image) i = some r ∧ Frontier e (unpack 4 body) (offset p i) s r
  reflect : ∀ {e i s q t n}, i ≤ p.length → Entry e i s → ScalarRAM (unpack 8 image) i (observe s) →
    Path (native e (unpack 4 body)) (offset p i) s q t n →
    fetch (unpack 4 body) q = some (.rv .ecall) → q = offset p p.length ∧
      ∃ k, k ≤ n ∧ Path (source (unpack 8 image)) i (observe s) p.length (observe t) k

variable {p : List Row} {rows : List (List Nat)} {raw : List Nat}
  {input image body : Artifact.Bytes} {e : Env} {s : Machine} {i n : Nat} {out : Source}

private theorem readback {width : Nat} {words : List Nat} {bytes : Artifact.Bytes}
    (pos : 0 < width) (packed : HostPacking.pack width words = some bytes) :
    unpack width bytes = words := by
  rw [unpack, HostPacking.pack_length packed, Nat.mul_div_cancel_left _ pos,
    HostPacking.unpack_pack packed]

theorem packed_correct (h : Program p rows raw)
    (isa : HostPacking.pack 8 rows.flatten = some image)
    (payload : HostPacking.pack32 (patched p raw) = some body) : Correct p image body := by
  have cells := readback (by decide) isa
  have code := readback (by decide) payload
  constructor
  · rw [HostPacking.pack_length isa, HostPacking.pack_length payload,
      (compact_size h.compacted).2, h.scalar.size.2, h.scalar.size.1]; omega
  · rw [cells, code]; exact fun lt => h.site lt
  · rw [cells, code]; exact ⟨fetch_end h.compacted (Nat.le_refl _), terminal h.scalar⟩
  · rw [cells, code]; exact fun le entry path => h.simulate le entry path
  · rw [cells, code]; exact fun entry lt address stop => h.fault entry lt address stop
  · rw [cells, code]; exact fun le entry mem path halt => h.reflect le entry mem path halt

/-- No additional operand, layout, branch or runtime preconditions on an
already emitted typed program. Runtime capabilities are local to `Entry`. -/
theorem emission_correct (typed : VectorPlan.Valid p)
    (emit : VectorPlan.Emission p raw rows input image body) : Correct p image body :=
  packed_correct ⟨typed, emit.compacted, emit.scalar⟩ emit.isa emit.payload

theorem emit (typed : VectorPlan.Valid p) (fields : ∀ ins ∈ reserve p, VectorPlan.operands ins = true)
    (space : (Isa.assemble (reserve p)).length ≤ 65536) (edges : VectorPlan.Edges p)
    (reach : VectorPlan.Reach p) :
    ∃ raw rows input image body, VectorPlan.Emission p raw rows input image body ∧ Correct p image body := by
  obtain ⟨_, _, _, _, _, result⟩ := VectorPlan.emit typed fields space edges reach
  exact ⟨_, _, _, _, _, result, emission_correct typed result⟩

theorem Correct.halt (h : Correct p image body) (entry : Entry e 0 s)
    (path : Path (source (unpack 8 image)) 0 (observe s) p.length out n) :
    ∃ t k, n ≤ k ∧ Path (native e (unpack 4 body)) 0 s (offset p p.length) t k ∧
      fetch (unpack 4 body) (offset p p.length) = some (.rv .ecall) ∧ observe t = out := by
  obtain ⟨_, _, t, k, count, run, _, eq⟩ := h.simulate (Nat.zero_le _) entry path
  exact ⟨t, k, count, run, h.terminal.2, eq⟩

theorem Correct.halt_iff (h : Correct p image body) (entry : Entry e 0 s)
    (mem : ScalarRAM (unpack 8 image) 0 (observe s)) :
    (∃ n, Path (source (unpack 8 image)) 0 (observe s) p.length out n) ↔
      ∃ q t k, Path (native e (unpack 4 body)) 0 s q t k ∧
        fetch (unpack 4 body) q = some (.rv .ecall) ∧ observe t = out := by
  constructor
  · rintro ⟨_, path⟩
    obtain ⟨_, _, _, run, stop, eq⟩ := h.halt entry path
    exact ⟨_, _, _, run, stop, eq⟩
  · rintro ⟨q, t, k, path, halt, rfl⟩
    obtain ⟨_, n, _, run⟩ := h.reflect (Nat.zero_le _) entry mem path halt
    exact ⟨n, run⟩

/-- On an unsuccessful next source fetch/execute, follow the common
payload up to the precise pending instruction. No later word is executed. -/
theorem Correct.fault_after (h : Correct p image body) (entry : Entry e 0 s)
    (path : Path (source (unpack 8 image)) 0 (observe s) i out n) (lt : i < p.length)
    (addr : ∀ r, fetchRow (unpack 8 image) i = some r → Addressed out r)
    (stop : source (unpack 8 image) i out = none) :
    ∃ r k t op m, fetchRow (unpack 8 image) i = some r ∧ Failure out r k op ∧
      Path (native e (unpack 4 body)) 0 s (offset p i + k) t m ∧
      fetch (unpack 4 body) (offset p i + k) = some op ∧
      native e (unpack 4 body) (offset p i + k) t = none ∧ observe t = out := by
  obtain ⟨_, _, u, _, _, run, ready, rfl⟩ := h.simulate (Nat.zero_le _) entry path
  obtain ⟨r, row, k, t, op, fail, stuck⟩ := h.fault ready lt addr stop
  obtain ⟨m, tail⟩ := stuck.path
  exact ⟨r, k, t, op, _, row, fail, run.trans tail, stuck.instruction, stuck.stuck, stuck.same⟩

end FormLang.Simd.VectorMixed
