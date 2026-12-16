import FormLang.Simd.VectorPatchSetup
import FormLang.Simd.VectorPatchFrame

/-!
# Execution of emitted RV64V patches

`packed_execution` links each compact vector row to the corresponding
instruction window in one and the same little-endian payload. It proves
both the word decode and the execution equation. The preconditions are
those of `VectorPlan.Valid`, the ordinary scalar lowering, successful
control compaction, and the machine projection in `VectorPatchMachine`.
They do not specify any patched word or assume any execution result.

`execute_init` establishes the configuration, `execute_body` covers all
body operations, `execute_body_iff` reflects normal exits and `body_frame`
frames the scalar bank and undeclared groups. `transfer_ebreak` and
`execute_init_rejected` give the precise stop before trap delivery.

These are local correspondences and a straight-line composition theorem,
not proofs of the named parser, execution of the patching guest, mixed
scalar/vector loops, physical coherence, or the full RISC-V specification.
-/
namespace FormLang.Simd.VectorPatch
open Relocation Backend.Rv64 Stage2

/-- Decode the words in the byte stream, then cut at the actual consecutive
relocation boundaries. There is no width or instruction oracle in this read. -/
def window (p : List Row) (k : Nat) (bytes : Artifact.Bytes) : List Nat :=
  ((HostPacking.unpack 4 bytes (bytes.length / 4)).drop (offset p k)).take
    (offset p (k+1) - offset p k)

/-- Per-site conclusions of `packed_execution`. For setup `n` is fixed by
the row. For other rows `i` is the resolved source instruction, not a
hypothesis about how the target will execute it. -/
structure RowExecution (p : List Row) (image : List (List Nat)) (bytes : Artifact.Bytes)
    (k : Nat) (v : Plan) : Prop where
  cells : image[k]? = some v.cells
  boundary : offset p (k+1) = offset p k + v.width
  words : window p k bytes = v.patch
  decoded : (window p k bytes).map decode = (expansion v).map some
  init : ∀ n, v = .init n → ∀ (e : Env) (s : Machine),
    e.writableVS = true → e.e64m2 = true → 128 ≤ s.cfg.vlen →
    run e (window p k bytes) (offset p k) s = some (.next (offset p (k+1)) 0 (initialized s n))
  body : ∀ (e : Env) (s : Machine) (i : Instr), Ready s → resolve s.bank v = some i →
    run e (window p k bytes) (offset p k) s = result (offset p k) s v (step s.vec i)

/-- One common group count, compact image and packed payload. The byte
length includes the terminal ECALL. No vector executed inside a body row
can see a second setup record. -/
theorem packed_execution {p : List Row} {image : List (List Nat)} {raw : List Nat}
    (typed : VectorPlan.Valid p) (payload : ScalarPayload p raw) (ok : compact p = some image) :
    ∃ n bytes, 0 < n ∧ n ≤ 16 ∧ p[0]? = some (.vector (.init n)) ∧
      HostPacking.pack32 (patched p raw) = some bytes ∧
      bytes.length = 4 * (offset p p.length + 1) ∧
      ∀ k v, p[k]? = some (.vector v) → RowExecution p image bytes k v ∧ (0 < k → v.Valid n) := by
  obtain ⟨_, bytes, _, packed, len, same, read⟩ := payload.packed typed.init_bound
  have count : bytes.length / 4 = raw.length := by rw [same, len, payload.size.1]; omega
  obtain ⟨n, tail, layout, pos, bound, _, body⟩ := id typed
  refine ⟨n, bytes, pos, bound, by rw [layout]; rfl, packed, same.trans len, fun k v src => ?_⟩
  have width : offset p (k+1) = offset p k + v.width := by
    rw [offset_succ src, Row.words, Plan.patch_length]
  have slice : window p k bytes = v.patch := by rw [window, count, read, patched_window payload src]
  obtain ⟨_, cells, row⟩ := compact_at ok src
  rw [compactRow] at row
  cases row
  have groups := typed.groups src
  refine ⟨⟨cells, width, slice, by rw [slice, decode_patch v groups], ?_, ?_⟩, ?_⟩
  · rintro m rfl e s can supported large
    rw [slice, width, execute_init can supported large (groups m rfl)]; rfl
  · intro e s i ready resolved
    rw [slice, execute_body e _ ready resolved]
  · intro positive
    cases k with
    | zero => omega
    | succ j =>
      rw [layout, List.getElem?_cons_succ] at src
      exact body _ (List.mem_iff_getElem?.mpr ⟨j, src⟩)

/-- A complete setup followed by adjacent vector operations. The entry
conditions do not require initialized scratch, active lanes or current
vector state. The scalar bank stays fixed throughout this fragment. -/
theorem execute_initialized_block {e : Env} (can : e.writableVS = true)
    (supported : e.e64m2 = true) {s : Machine} (large : 128 ≤ s.cfg.vlen)
    (gp : s.rd 3 = BitVec.ofNat 64 GP_VA) {n : Nat} (bound : n ≤ 16) (pc : Nat)
    {vs : List Plan} {is : List Instr} (rows : vs.map (resolve s.bank) = is.map some) :
    completed (run e ((Plan.init n).patch ++ vs.flatMap Plan.patch) pc s) =
      Simd.run (initialized s n).vec is := by
  rw [run_append (execute_init can supported large bound pc)]
  exact execute_block e _ (initialized_ready n large gp) (by rw [(initialized_frame s n).1]; exact rows)

end FormLang.Simd.VectorPatch

/-! ## Live emission controls

The compact rows and payload below were read from `./form --kind form`
and `./form` (ELF offset 0x5000) for this input. They are finite tests,
not hypotheses of the correspondence proofs.

```
registers x y
vectors a b c d e f g h i j k l m n o z
x = 17
y = 32
z = x
a = z
b = ~a
c = [x]
c = b + c
d = z - b
e = c * d
f = d & e
g = e | f
h = f ^ g
i = g << h
z = h >> i
[y] = z
```
-/
namespace FormLang.Simd.VectorPatch.Cases
open Relocation Backend.Rv64 Stage2

private def body : List Row :=
  [.scalar (.basic (.li 0 17)), .scalar (.basic (.li 1 32)),
   .vector (.splat 15 0), .vector (.mov 0 15), .vector (.complement 1 0), .vector (.load 2 0),
   .vector (.bin .add 2 1 2), .vector (.bin .sub 3 15 1), .vector (.bin .mul 4 2 3),
   .vector (.bin .band 5 3 4), .vector (.bin .bor 6 4 5), .vector (.bin .bxor 7 5 6),
   .vector (.bin .shl 8 6 7), .vector (.bin .shr 15 7 8), .vector (.store 15 1)]

private def probe : List Row := .vector (.init 16) :: body

private def raw : List Nat := List.replicate 26 0x12000073 ++ [0x1100293, 0x2000313] ++
  List.replicate 27 0x12000073 ++ [0x73]

theorem admitted : VectorPlan.Valid probe := by
  refine ⟨16, body, rfl, by decide, by decide, by simp [body], ?_⟩
  simp [body, Row.Valid, Plan.Valid]

theorem scalar_emission : ScalarPayload probe raw := by
  refine ⟨rfl, ?_⟩
  rw [Reloc.words_eq]; rfl

theorem compact_emission : compact probe = some
    [[16,16,0,0], [0,0,17,0], [0,1,32,0], [19,15,0,0], [17,0,15,0], [18,1,0,0], [20,2,0,0],
     [22,2,1,2], [23,3,15,1], [24,4,2,3], [25,5,3,4], [26,6,4,5], [27,7,5,6], [28,8,6,7],
     [29,15,7,8], [21,15,1,0]] := by decide

theorem patched_emission : patched probe raw =
    [0x20000213, 0x10022073, 0xcd927257, 0xffc20213, 0x20463, 0x100073, 0x10000b7, 0xffd08093,
     0x1137, 0xffd10113, 0x5e003057, 0x5e003157, 0x5e003257, 0x5e003357, 0x5e003457, 0x5e003557,
     0x5e003657, 0x5e003757, 0x5e003857, 0x5e003957, 0x5e003a57, 0x5e003b57, 0x5e003c57,
     0x5e003d57, 0x5e003e57, 0x5e003f57, 0x1100293, 0x2000313, 0x5e02cf57, 0x5e0f0057,
     0x2e0fb157, 0x12f863, 0x22e863, 0xdfd28213, 0x227463, 0x100073, 0x329213, 0x320233,
     0x2027207, 0x2220257, 0xbe10357, 0x96432457, 0x26640557, 0x2a850657, 0x2ea60757,
     0x96c70857, 0xa2e80f57, 0x137863, 0x236863, 0xdfd30213, 0x227463, 0x100073, 0x331213,
     0x320233, 0x2027f27, 0x73] := by decide

/-- Change m2 to m1, clear vm, start an odd group, or corrupt the
mandatory vmv vs2 field. None decodes as a supported operation. -/
theorem reject_mutations : decode 0xcd827257 = none ∧ decode 0x00027207 = none ∧
    decode 0x02027287 = none ∧ decode 0x5e1f0057 = none := by decide

end FormLang.Simd.VectorPatch.Cases
