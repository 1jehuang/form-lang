import FormLang.Simd.VectorMixed

/-!
# Mixed execution controls

One word is initialized by SD, read by VLE64, complemented and stored back
by VSE64. A scalar LD picks up `2^64 - 2`. A two-iteration loop broadcasts
the counter, stores four copies, reloads it and adds one. The BEQ first
falls through and then takes the terminal edge on wrap. The backward jump
crosses a guarded transfer: its three signed deltas are -12 (reserved),
-5 (compact), -14 (native). The concrete computations below test the model,
not the guest, and are not used by the general simulation theorems.
-/
namespace FormLang.Simd.VectorMixed.Cases
open Relocation VectorPatch Backend.Rv64

private def tail : List Row :=
  [.scalar (.basic (.li 0 32)), .scalar (.basic (.li 1 1)), .scalar (.basic (.st 0 1)),
   .vector (.load 0 0), .vector (.complement 0 0), .vector (.store 0 0),
   .scalar (.basic (.ld 2 0)), .vector (.splat 0 2), .vector (.store 0 0),
   .scalar (.basic (.ld 2 0)), .scalar (.basic (.add 2 2 1)), .scalar (.bz 2 2), .scalar (.jmp (-12))]

private def p := Row.vector (.init 1) :: tail

private def rows :=
  [[16,1,0,0], [0,0,32,0], [0,1,1,0], [4,0,1,0], [20,0,0,0], [18,0,0,0], [21,0,0,0],
   [3,2,0,0], [19,0,2,0], [21,0,0,0], [3,2,0,0], [1,2,2,1], [6,2,0,2], [7,1,5,0]]

private def raw := List.replicate 11 0x12000073 ++
  [0x02000293, 0x00100313, 0x00329213, 0x00320233, 0x00623023] ++
  List.replicate 17 0x12000073 ++ [0x00329213, 0x00320233, 0x00023383] ++
  List.replicate 9 0x12000073 ++ [0x00329213, 0x00320233, 0x00023383, 0x006383b3,
    0x00038463, 0xfc9ff06f, 0x00000073]

-- Definitional evaluation of `lowerFrom` over the 45 reserved slots.
set_option maxRecDepth 2048 in
private theorem program : Program p rows raw := by
  refine ⟨⟨1, tail, rfl, Nat.zero_lt_one, by decide, by simp [tail], ?_⟩, by decide, rfl, ?_⟩
  · simp [tail, Row.Valid, Plan.Valid]
  · rw [Reloc.words_eq]; rfl

private def env : Env := ⟨true, true⟩
private def initial : Machine :=
  ⟨fun r => if r = 3 then BitVec.ofNat 64 GP_VA else 0, ⟨false, 128, 0, 0, 0, 0⟩,
   ⟨fun _ _ => 17, fun a => if a < 64 then some 0 else none⟩⟩

private def walk {α : Type} (f : Nat → α → Option (Nat × α)) : Nat → Nat → α → Option (Nat × α)
  | 0, pc, s => some (pc, s)
  | n+1, pc, s => (f pc s).bind fun p => walk f n p.1 p.2

private theorem walked {α : Type} {f : Nat → α → Option (Nat × α)} {pc j n : Nat} {s t : α}
    (h : walk f n pc s = some (j,t)) : Path f pc s j t n := by
  induction n generalizing pc s with
  | zero => cases h; exact .refl
  | succ n ih =>
    rw [walk] at h
    obtain ⟨⟨_, _⟩, first, rest⟩ := Option.bind_eq_some_iff.mp h
    exact .step first (ih rest)

private def sample (p : Nat × Source) :=
  (p.1, p.2.bank 2, p.2.vec.mem 32, p.2.vec.mem 35, p.2.vec.mem 36)

private theorem result : (walk (source rows.flatten) 19 0 (observe initial)).map sample =
    some (14, 0, some (BitVec.allOnes 64), some (BitVec.allOnes 64), some 0) := by decide

/-- A normal path with shared memory effects and a backward edge. The
word immediately after the store span stays unchanged. -/
theorem mixed_exit : ∃ t k, 19 ≤ k ∧ Path (native env (patched p raw)) 0 initial 51 t k ∧
    fetch (patched p raw) 51 = some (.rv .ecall) ∧ t.bank 2 = 0 ∧
    t.vec.mem 32 = some (BitVec.allOnes 64) ∧ t.vec.mem 35 = some (BitVec.allOnes 64) ∧
    t.vec.mem 36 = some 0 := by
  obtain ⟨⟨pc, s⟩, path, eq⟩ := Option.map_eq_some_iff.mp result
  simp only [sample, Prod.mk.injEq] at eq
  obtain ⟨rfl, reg, first, last, outside⟩ := eq
  have entry : Entry env 0 initial := ⟨rfl, rfl, Nat.le_refl _, rfl⟩
  obtain ⟨_, _, t, k, count, run, _, rfl⟩ := program.simulate (Nat.zero_le _) entry (walked path)
  exact ⟨t, k, count, run, terminal program.scalar, reg, first, last, outside⟩

/-- Independent finite target control, skipping actual untaken words. -/
theorem native_count :
    (walk (native env (patched p raw)) 52 0 initial).map (fun x => sample (x.1, observe x.2)) =
      some (51, 0, some (BitVec.allOnes 64), some (BitVec.allOnes 64), some 0) := by decide

private def atLoad (x : Word) := (initialized initial 1).setX 5 x

private theorem ready (x : Word) : Ready (atLoad x) :=
  ⟨⟨rfl, Nat.le_refl _, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

theorem crosses_uart :
    Stalled env (patched p raw) 16 (atLoad 4093) 20 (tested (atLoad 4093) 0) .ebreak :=
  bad_guard env program.scalar (ready _) (i := 4) (store := false) (r := 0) (a := 0) rfl (by decide)

theorem missing_last :
    Stalled env (patched p raw) 16 (atLoad 61) 23 ((atLoad 61).setX 4 (effective 61))
      (.unit64 false 0 4) :=
  missing_word env program.scalar (ready _) (i := 4) (store := false) (r := 0) (a := 0) rfl
    (by decide) (by decide)

private def spin := [Row.vector (.init 1), .scalar (.bz 0 0)]
private def spinRaw := List.replicate 11 0x12000073 ++ [0x00028063, 0x73]
private def spinImage := [16,1,0,0,6,0,0,0].flatMap (le · 8)
private def spinBody := (patched spin spinRaw).flatMap (le · 4)

/-- A taken BEQ with zero displacement is a real self edge, not failure
of a forward-only scan. This control starts from both packed byte streams. -/
theorem self_edge : Unbounded (native env (unpack 4 spinBody)) 0 initial := by
  have program : Program spin [[16,1,0,0], [6,0,0,0]] spinRaw := by
    refine ⟨⟨1, [.scalar (.bz 0 0)], rfl, Nat.zero_lt_one, by decide, by simp, ?_⟩, by decide, rfl, ?_⟩
    · simp [Row.Valid]
    · rw [Reloc.words_eq]; rfl
  have ok : Correct spin spinImage spinBody := packed_correct program
    (Stage2.HostPacking.pack_exact.mpr ⟨by decide, by decide, rfl⟩)
    (Stage2.HostPacking.pack_exact.mpr ⟨by decide, program.scalar.bound program.typed.init_bound, rfl⟩)
  apply ok.unbounded (show Entry env 0 initial from ⟨rfl, rfl, Nat.le_refl _, rfl⟩)
  let s := (observe initial).clear 1
  have loop (k : Nat) : Path (source (unpack 8 spinImage)) 1 s 1 s k := by
    induction k with
    | zero => exact .refl
    | succ _ ih => exact .step rfl ih
  intro k
  exact ⟨1, s, k+1, Nat.le_succ _, .step rfl (loop k)⟩

end FormLang.Simd.VectorMixed.Cases
