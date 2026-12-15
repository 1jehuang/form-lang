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
