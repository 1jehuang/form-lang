import FormLang.Simd.VectorPatchBody
import FormLang.Simd.VectorPlanRow

/-!
# Register frames across patch boundaries

In the scalar backend semantics every retained scalar word preserves x1,
x2 and gp, even the interior words of a literal or saturating subtract.
The body patch, in turn, preserves all 27 scalar homes, the bounds and
gp, and can only change a declared vector group. This is a register frame,
not an assumption or proof of a complete mixed scalar/vector trace.
-/
namespace FormLang.Simd.VectorPatch
open Relocation Backend.Rv64 Stage2

private def apart : RInstr → Prop
  | .addi d .. | .addiw d .. | .lui d .. | .slli d .. | .add d ..
  | .sub d .. | .sltu d .. | .and d .. | .ld d .. => 4 ≤ d
  | _ => True

private theorem apart_rd {i : RInstr} (h : apart i) (t : RSt) {r : Nat} (hr : r < 4) :
    (exec1 i t).rd r = t.rd r := by
  have set (d v : Nat) (hd : 4 ≤ d) : (t.set d v).rd r = t.rd r := by
    rw [RSt.rd, RSt.rd, set_x _ _ _ _ (by omega), ite_eq_right (show r ≠ d by omega)]
  cases i <;> first | rfl | exact set _ _ h

private theorem apart_li {d : Nat} (hd : 4 ≤ d) (fuel : Nat) (x : Int) :
    ∀ i ∈ liS d fuel x, apart i := by
  induction fuel generalizing x with
  | zero => simp [liS]
  | succ fuel ih =>
    rw [liS]
    split
    · simp [apart, hd]
    split
    · dsimp only; split <;> simp [apart, hd]
    · intro i mem
      rcases List.mem_append.mp mem with pre | last
      · exact ih _ i pre
      · split at last <;> simp at last <;> rcases last with rfl | rfl <;> exact hd

private theorem apart_basic {b : Isa.Basic} {chunk : List RInstr} (ok : lowerB b = .ok chunk) :
    ∀ i ∈ chunk, apart i := by
  cases b with
  | li => obtain ⟨_, _, rfl⟩ := lowerB_li ok; exact apart_li (by omega) _ _
  | add => obtain ⟨_, _, _, rfl⟩ := lowerB_add ok; simp [apart]; omega
  | sub => obtain ⟨_, _, _, rfl⟩ := lowerB_sub ok; simp [apart, TP]; omega
  | ld => obtain ⟨_, _, rfl⟩ := lowerB_ld ok; simp [apart, TP]; omega
  | st => obtain ⟨_, _, rfl⟩ := lowerB_st ok; simp [apart, TP]
  | fence => cases ok; simp [apart]
  | ldw | stw => cases ok

private theorem apart_chunk {c : List Isa.Instr} {k : Nat} {ins : Isa.Instr} {chunk : List RInstr}
    (ok : lowerI c k ins = .ok chunk) : ∀ i ∈ chunk, apart i := by
  cases ins with
  | basic b => exact apart_basic (b := b) ok
  | bz => obtain ⟨_, _, _, rfl⟩ := lowerI_bz ok; simp [apart]
  | jmp => obtain ⟨_, _, rfl⟩ := lowerI_jmp ok; simp [apart]

/-- Fetch and decode any retained scalar slot, including multiword
expansions. No assumptions about values, paths or arithmetic safety are
necessary for this frame. x4 is intentionally excluded. -/
theorem scalar_frame {p : List Row} {raw : List Nat} {i k : Nat} {ins : Isa.Instr}
    (payload : ScalarPayload p raw) (src : p[i]? = some (.scalar ins)) (slot : k < rvLen ins) :
    ∃ op, ((patched p raw)[offset p i + k]?).bind NativeDecode.decode = some op ∧
      ∀ (t : RSt) (r : Nat), r < 4 → (exec1 op t).rd r = t.rd r := by
  obtain ⟨code, lowered, rfl⟩ := payload.lowered
  obtain ⟨lt, hit⟩ := List.getElem?_eq_some_iff.mp (reserve_scalar src)
  obtain ⟨chunk, pre, post, ok, layout, len⟩ := (lowerFrom_layout _ _ _ _ lowered).1 _ lt
  rw [hit] at ok
  change pre.length = start (reserve p) (oldPC p i) at len
  rw [start_reserve] at len
  have hk : k < chunk.length := by rw [lowerI_len ok]; exact slot
  have read : code[offset p i + k]? = some chunk[k] := by
    rw [layout, List.append_assoc, ← len, List.getElem?_append_right (by omega),
      Nat.add_sub_cancel_left, List.getElem?_append_left hk, List.getElem?_eq_getElem hk]
  rw [patched_scalar _ src slot, List.getElem?_map, read, Option.map_some, Option.bind_some,
    NativeDecode.lowerA_decode lowered _ (List.mem_iff_getElem?.mpr ⟨_, read⟩)]
  refine ⟨_, rfl, fun t r hr => ?_⟩
  rw [NativeDecode.exec_canonical]
  exact apart_rd (apart_chunk ok _ (List.getElem_mem hk)) t hr

/-- A typed body plan resolves without a fabricated instruction. Its
only possible destination is below the declared group count. -/
theorem resolve_valid {n : Nat} {v : Plan} (valid : v.Valid n) (bank : Fin 27 → Word) :
    ∃ i, resolve bank v = some i ∧ ∀ r : Reg, n ≤ r.val → some r ≠ i.dst? := by
  cases v with
  | init => contradiction
  | store => exact ⟨_, rfl, fun _ _ => nofun⟩
  | mov d a | complement d a | bin _ d a _ | load d a | splat d a =>
    have lt : d.val < n := by simp only [Plan.Valid] at valid; first | exact valid | exact valid.1
    refine ⟨_, rfl, fun r large eq => ?_⟩
    change some r = some d at eq
    cases eq; omega

/-- At every normally reached successor the scratch invariant is reusable,
the configuration is unchanged and even undeclared active groups are framed. -/
theorem body_frame (e : Env) {s t : Machine} (h : Ready s) {v : Plan} {n : Nat}
    (valid : v.Valid n) {pc q k : Nat} (normal : run e v.patch pc s = some (.next q k t)) :
    q = pc + v.width ∧ k = 0 ∧ Ready t ∧ t.cfg = s.cfg ∧ t.bank = s.bank ∧
      (∀ x, x ≠ 4 → t.rd x = s.rd x) ∧ ∀ r : Reg, n ≤ r.val → t.vec.regs r = s.vec.regs r := by
  obtain ⟨i, body, dst⟩ := resolve_valid valid s.bank
  obtain ⟨u, act, rfl, rfl, rfl⟩ := (execute_body_iff e pc h body q k t).mp normal
  obtain ⟨cfg, bank, rd⟩ := finish_frame s v u
  refine ⟨rfl, rfl, h.finish v u, cfg, bank, rd, fun r large => ?_⟩
  rw [finish_vec]
  exact step_reg_frame act r (dst r large)

end FormLang.Simd.VectorPatch
