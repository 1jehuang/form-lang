import FormLang.Simd.RelocationPayload

/-!
# SIMD control relocation

The input is a list of parsed scalar rows and consumed vector plan rows,
with scalar offsets in *reserved* coordinates. `compact_edge_iff` gives the
exact valid destinations, `compact_interior` rules out publication with an
interior edge, and `ScalarPayload` relates actual scalar lowering to the
in-place patch stream. `control_step` connects the three program counters
using the existing ISA fetch/step and scalar RV64 decoder/next functions.

This is a proof of the relocation algorithm, not execution of the guest
that implements it. It does not prove source planning, full input validation,
vector execution, or that a concrete machine has preserved the scalar homes.
-/
namespace FormLang.Simd.Relocation
open Backend.Rv64 Stage2

/-- For any loaded base, the two fetched ISA controls and the decoded native
word in the patched body select the same next boundary. This covers taken
edges, conditional fall-through and the terminal. A conditional needs only
its tested scalar register to agree. Jumps have no register hypothesis. -/
theorem control_step {p : List Row} {raw : List Nat} {image : List (List Nat)}
    {i m : Nat} {e : Edge} (payload : ScalarPayload p raw) (ok : compact p = some image)
    (src : p[i]? = some (.scalar (e.instr m))) (canonical : e.back = true → 0 < m)
    (base : Nat) (s : Isa.MSt) (t : RSt)
    (home : ∀ r, e = .cond r → t.rd (5 + r.val) = s.regs r.val) :
    ∃ k, 0 < k ∧ k ≤ p.length ∧
      (Isa.fetchW (Isa.loadImg s.mem base (Isa.assemble (reserve p))) base
        (reserve p).length (oldPC p i)).map (fun ins => (Isa.stepI ins (oldPC p i) s).1) =
          some (oldPC p k : Int) ∧
      (Isa.fetchW (Isa.loadImg s.mem base image.flatten) base image.length i).map
        (fun ins => (Isa.stepI ins i s).1) = some (k : Int) ∧
      (((patched p raw)[offset p i]?).bind NativeDecode.decode).bind
        (fun ins => Backend.Rv64.next ins (offset p i) t) = some (offset p k : Int) := by
  obtain ⟨j, q, pos, le, old, new, row, _, decode⟩ := relocated_control payload ok src canonical
  rw [Isa.fetchW_load, compact_fetch ok row, decode]
  simp only [Isa.fetch, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast, reserve_scalar src,
    Option.map_some, Option.bind_some]
  have lands : (offset p i : Int) + ((offset p j : Int) - offset p i) = offset p j := by omega
  cases e with
  | jump b =>
    refine ⟨j, pos, le, ?_⟩
    simp only [Edge.back] at old new
    simp [Edge.instr, Edge.native, Isa.stepI, Backend.Rv64.next, old, new, lands]
  | cond r =>
    have tested := home r rfl
    have zero : t.rd 0 = 0 := rfl
    simp only [Edge.back, signed, Bool.false_eq_true, ↓reduceIte] at old new
    by_cases taken : s.regs r.val = 0
    · refine ⟨j, pos, le, ?_⟩
      simp [Edge.instr, Edge.native, Isa.stepI, Backend.Rv64.next, tested, zero, taken, old, new, lands]
    · have oldNext : oldPC p (i+1) = oldPC p i + 1 := oldPC_succ src
      have rvNext : offset p (i+1) = offset p i + 1 := offset_succ src
      refine ⟨i+1, Nat.succ_pos _, (List.getElem?_eq_some_iff.mp src).choose, ?_⟩
      simp [Edge.instr, Edge.native, Isa.stepI, Backend.Rv64.next, tested, zero, taken, oldNext, rvNext]

end FormLang.Simd.Relocation

/-! ## Emission controls

These are finite regression witnesses, not assumptions in `control_step`.
The literal rows and words below were read as little-endian u64s from
`./form --kind form` and u32s from `./form` at ELF offset 0x5000 for:

```
registers x
vectors a
x = 0
loop:
a = [x]
a = a + a
if x > 0 goto loop
goto done
[x] = a
x = 4294967297
done:
```

Compare also plain Sys `A 35` with the scalar rows of `reserve`, where
all 28 reserved slots are `[5,0,0,0]`. The one changed control in the
negative case is accepted by that scalar compiler, not by compaction.
-/
namespace FormLang.Simd.Relocation.Cases
open Backend.Rv64 Stage2

private def probe (back terminal : Int) : List Row :=
  [.vector (.init 1), .scalar (.basic (.li 0 0)), .vector (.load 0 0),
   .vector (.bin .add 0 0 0), .scalar (.basic (.li 1 0)), .scalar (.basic (.sub 2 0 1)),
   .scalar (.bz 2 2), .scalar (.jmp back), .scalar (.jmp terminal),
   .vector (.store 0 0), .scalar (.basic (.li 0 4294967297))]

private def scalarWords (jump : Nat) : List Nat :=
  List.replicate 11 0x12000073 ++ [0x293] ++ List.replicate 9 0x12000073 ++
  [0x313, 0x62b233, 0x406283b3, 0xfff20213, 0x43f3b3, 0x38463, jump, 0x300006f] ++
  List.replicate 8 0x12000073 ++ [0x1002b7, 0xc29293, 0x128293, 0x73]

theorem scalar_emission : ScalarPayload (probe (-12) 10) (scalarWords 0xfc5ff06f) := by
  refine ⟨rfl, ?_⟩
  rw [Reloc.words_eq]; rfl

/-- Both jumps cross eight-slot transfers. The forward jump also crosses
one three-word literal and targets the terminal. -/
theorem compact_emission : compact (probe (-12) 10) = some
    [[16,1,0,0], [0,0,0,0], [20,0,0,0], [22,0,0,0], [0,1,0,0], [2,2,0,1],
     [6,2,0,2], [7,1,5,0], [7,0,3,0], [21,0,0,0], [0,0,4294967297,0]] := by decide

theorem patched_emission : patched (probe (-12) 10) (scalarWords 0xfc5ff06f) =
    [0x20000213, 0x10022073, 0xcd927257, 0xffc20213, 0x20463, 0x100073,
     0x10000b7, 0xffd08093, 0x1137, 0xffd10113, 0x5e003057, 0x293,
     0x12f863, 0x22e863, 0xdfd28213, 0x227463, 0x100073, 0x329213, 0x320233,
     0x2027007, 0x2000057, 0x313, 0x62b233, 0x406283b3, 0xfff20213, 0x43f3b3,
     0x38463, 0xfc5ff06f, 0x300006f, 0x12f863, 0x22e863, 0xdfd28213, 0x227463,
     0x100073, 0x329213, 0x320233, 0x2027027, 0x1002b7, 0xc29293, 0x128293, 0x73] := by decide

/-- Changing the jump at scalar PC 24 from -12 to -11 moves the target to
PC 13, one slot inside the load. Only payload word 27 changes in plain Sys. -/
theorem interior_control : ScalarPayload (probe (-11) 10) (scalarWords 0xfc9ff06f) ∧
    compact (probe (-11) 10) = none := by
  refine ⟨⟨rfl, ?_⟩, ?_⟩
  · rw [Reloc.words_eq]; rfl
  · exact compact_interior (e := .jump true) (m := 11) (i := 7) (j := 2) (k := 1)
      (v := .load 0 0) rfl (by decide) rfl (by decide) (by decide) (by decide)

/-- Old PC 25 + 11 = 36 is one past the terminal. In contrast to the
interior mutation this also fails in ordinary scalar relocation. -/
theorem beyond_terminal : (Reloc.words (reserve (probe (-12) 11))).toOption = none ∧
    compact (probe (-12) 11) = none := by
  rw [Reloc.words_eq]
  exact ⟨rfl, by decide⟩

/-- Forward interior, setup interior, forbidden PC zero, negative zero and
an unsupported backward conditional. Positive zero at a nonzero source is
a legal self edge. -/
theorem rejection_controls :
    compact (probe (-12) 2) = none ∧ compact (probe (-23) 10) = none ∧
    compact (probe (-24) 10) = none ∧
    retarget (probe (-12) 10) 7 true 0 = none ∧ retarget (probe (-12) 10) 7 false 0 = some 0 ∧
    compactRow (probe (-12) 10) 6 (.scalar (.bz 2 (-1))) = none := by decide

private def shipped : List Row :=
  [.vector (.init 3)] ++ (List.range 8).flatMap (fun n =>
    [.scalar (.basic (.li 1 (16+n))), .scalar (.basic (.li 2 (1+n))), .scalar (.basic (.st 1 2))]) ++
  [.scalar (.basic (.li 1 10)), .vector (.splat 1 1), .scalar (.basic (.li 1 1)),
   .vector (.splat 2 1), .scalar (.basic (.li 0 0)), .scalar (.basic (.li 1 16)),
   .scalar (.basic (.add 1 1 0)), .vector (.load 0 1), .vector (.bin .mul 0 0 1),
   .vector (.bin .add 0 0 2), .scalar (.basic (.li 1 32)), .scalar (.basic (.add 1 1 0)),
   .vector (.store 0 1), .scalar (.basic (.li 1 4)), .scalar (.basic (.add 0 0 1)),
   .scalar (.basic (.li 1 8)), .scalar (.basic (.sub 2 1 0)), .scalar (.bz 2 2), .scalar (.jmp (-27))]

/-- `examples/simd.form`: the last jump crosses both transfers. -/
theorem shipped_loop : oldPC shipped 43 = 69 ∧ oldPC shipped 30 = 42 ∧
    (compact shipped).bind (·[43]?) = some [7,1,13,0] ∧
    offset shipped 43 = 88 ∧ offset shipped 30 = 58 ∧
    NativeDecode.decode 0xf89ff06f = some (.j (-30)) := by decide

end FormLang.Simd.Relocation.Cases
