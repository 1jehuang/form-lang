import FormLang.Stage2.ProofVectorLiveMachine

/-!
# Mixed instruction fetch from live RAM

Use `NativeFetch`'s coherent S-mode Sv39/PMP model (privileged ISA v1.12),
with stable boot CSRs, ordinary byte RAM and no asynchronous interference.
Both the code PTE and the instruction bytes come from the current resident
segment. Decoding does not establish RV64V capabilities, execution or trap
delivery.
-/
namespace FormLang.Stage2.ProofVector.Live
open Backend.Rv64 NativeBootstrap NativePhysical
open Simd.VectorPatch (Op)

/-- The complete fetch footprint, independent of whether the word decodes. -/
structure FetchedWord (t : NativeBootStub.State) (m : Bytes) (i w : Nat) : Prop where
  entry : t.pc = PAYLOAD
  aligned : (t.pc + 4*i) % 4 = 0
  below : t.pc + 4*i + 4 ≤ DIGITS
  walk : ∀ k < 4, NativeFetch.translate t m (t.pc + 4*i + k) = some (t.pc + 4*i + k)
  physical : readLE m (t.pc + 4*i) 4 = w
  encoded : NativeFetch.word t m i = some w

private theorem read_four {t m va}
    (walk : ∀ k < 4, NativeFetch.translate t m (va+k) = some (va+k)) :
    NativeFetch.read t m va 4 = some (readLE m va 4) := by
  erw [NativeFetch.read, walk 0 (by decide), NativeFetch.read, walk 1 (by decide),
    NativeFetch.read, walk 2 (by decide), NativeFetch.read, walk 3 (by decide)]
  rfl

/-- Transport the word index from the boot bytes to the current segment.
No equality of RAM outside that segment is needed. -/
theorem fetched_word {i w file d t m} (start : Boot.Start file d t)
    (image : NativeTrapRun.Resident file m)
    (hit : (Boot.code file (Boot.bytes t))[i]? = some w) : FetchedWord t m i w := by
  rw [start.code_eq, ← Boot.code_eq image] at hit
  obtain ⟨below,physical⟩ := start.instruction hit
  rw [← start.ready.pc] at below physical
  have aligned : (t.pc + 4*i) % 4 = 0 := by rw [start.ready.pc]; unfold PAYLOAD RAM; omega
  have walk : ∀ k < 4, NativeFetch.translate t m (t.pc + 4*i + k) = some (t.pc + 4*i + k) := by
    intro k lt
    apply NativeFetch.identity start.ready image start.tablesRead
    · rw [start.ready.pc]; unfold PAYLOAD; omega
    · unfold DIGITS at below; omega
  refine ⟨start.ready.pc, aligned, below, walk, physical, ?_⟩
  dsimp only [NativeFetch.word, Int.toNat_natCast]
  rw [ite_eq_left ⟨Int.natCast_nonneg i, aligned⟩, read_four walk, physical]

structure Fetched (t : NativeBootStub.State) (m : Bytes) (i w : Nat) (op : Op) : Prop
    extends FetchedWord t m i w where
  decode : Simd.VectorPatch.decode w = some op

theorem Fetched.decoded {t m i w op} (h : Fetched t m i w op) : fetch t m i = some op := by
  rw [fetch, h.encoded, Option.bind_some, h.decode]

/-- Retain the actual word and all four live translations, including for stops. -/
theorem fetched {i op file d t m} (start : Boot.Start file d t)
    (image : NativeTrapRun.Resident file m)
    (hit : Simd.VectorMixed.fetch (Boot.code file (Boot.bytes t)) i = some op) :
    ∃ w, Fetched t m i w op := by
  obtain ⟨w,word,decode⟩ := Option.bind_eq_some_iff.mp hit
  exact ⟨w, fetched_word start image word, decode⟩

theorem fetch_eq {i op file d t m} (start : Boot.Start file d t)
    (image : NativeTrapRun.Resident file m)
    (hit : Simd.VectorMixed.fetch (Boot.code file (Boot.bytes t)) i = some op) :
    fetch t m i = some op := by
  obtain ⟨_, h⟩ := fetched start image hit
  exact h.decoded

end FormLang.Stage2.ProofVector.Live
