import FormLang.Simd.VectorMixedLiteral
import FormLang.Simd.VectorMixedPatch

/-!
# Scalar expansions with the vector invariant live

The instruction sequence comes from `lowerB`, its fetches from `Span`.
In particular the subtraction mask and the two instructions preparing a
load/store operate on the pre-state even if scalar homes are aliased. A
scalar store commits to the very same `vec.mem` seen by the next RVV load.
-/
namespace FormLang.Simd.VectorMixed
open Relocation VectorPatch Backend.Rv64 Stage2

variable {code : List Nat} {pc a b d : Nat} {s : Machine} {out : Source}

theorem observe_reg (s : Machine) {r : Nat} (hr : r ≤ 26) :
    (observe s).reg r = s.rd (5+r) := by
  rw [Source.reg, dite_eq_left (show r < 27 by omega)]; rfl

private theorem observe_set (s : Machine) (d : Nat) (x : Word) :
    observe (s.setX (5+d) x) = (observe s).set d x := by
  unfold observe Source.set
  congr 1
  funext r
  simp [Machine.bank, home, Machine.rd, Machine.setX]

private theorem observe_scratch (s : Machine) (x : Word) : observe (s.setX 4 x) = observe s := by
  rw [observe, bank_setX _ _ _ (by decide)]; rfl

private theorem set_home (h : Ready s) (d : Nat) (x : Word) : Ready (s.setX (5+d) x) := by
  refine ⟨h.cfg, ?_, ?_, ?_⟩ <;> rw [rd_setX_ne _ _ _ _ (by omega)]
  · exact h.upper
  · exact h.lower
  · exact h.gp

private theorem issued (e : Env) {op : RInstr} {tail : List RInstr} {t : Machine}
    (span : Span code pc (op :: tail)) (s : Machine)
    (act : execute e pc s (.rv (NativeDecode.canonical op)) = some (pc+1,t)) :
    native e code pc s = some (pc+1, t) := by rw [native, span.head, Option.bind_some, act]

private theorem saturated (x y : Word) :
    (x - y) &&& ((if x < y then (1 : Word) else 0) + BitVec.ofInt 64 (-1)) =
      BitVec.ofNat 64 (x.toNat - y.toNat) := by
  by_cases lt : x < y
  · rw [ite_eq_left lt, show 1 + BitVec.ofInt 64 (-1) = 0#64 from rfl, BitVec.and_zero,
      Nat.sub_eq_zero_of_le (Nat.le_of_lt (BitVec.lt_def.mp lt))]
  · rw [ite_eq_right lt, show 0 + BitVec.ofInt 64 (-1) = BitVec.allOnes 64 from rfl,
      BitVec.and_allOnes, ← BitVec.toNat_sub_of_le (BitVec.not_lt.mp lt),
      BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem subtract (e : Env) (h : Ready s)
    (span : Span code pc [.sltu 4 (5+a) (5+b), .sub (5+d) (5+a) (5+b),
      .addi 4 4 (-1), .and (5+d) (5+d) 4]) :
    ∃ t, Path (native e code) pc s (pc+4) t 4 ∧ Ready t ∧ observe t =
      (observe s).set d (BitVec.ofNat 64 ((s.rd (5+a)).toNat - (s.rd (5+b)).toNat)) := by
  let x := s.rd (5+a)
  let y := s.rd (5+b)
  let flag : Word := if x < y then 1 else 0
  let t := s.setX 4 flag
  let u := t.setX (5+d) (x-y)
  let v := u.setX 4 (flag + BitVec.ofInt 64 (-1))
  let w := BitVec.ofNat 64 (x.toNat - y.toNat)
  have first := issued e span s (t := t) rfl
  have second := issued e span.tail t (t := u) (by
    change some (pc+1+1, t.setX (5+d) (t.rd (5+a) - t.rd (5+b))) = _
    rw [show t.rd (5+a) = x from rd_setX_ne _ _ _ _ (by omega),
      show t.rd (5+b) = y from rd_setX_ne _ _ _ _ (by omega)])
  have third := issued e span.tail.tail u (t := v) (by
    change some (pc+1+1+1, u.setX 4 (u.rd 4 + BitVec.ofInt 64 (-1))) = _
    rw [show u.rd 4 = flag by unfold u t; rw [rd_setX_ne _ _ _ _ (by omega), rd_setX _ _ (by decide)]])
  have fourth := issued e span.tail.tail.tail v (t := v.setX (5+d) w) (by
    change some (pc+4, v.setX (5+d) (v.rd (5+d) &&& v.rd 4)) = _
    have dest : v.rd (5+d) = x-y := by
      unfold v u; rw [rd_setX_ne _ _ _ _ (by omega), rd_setX _ _ (by omega)]
    rw [dest, show v.rd 4 = flag + BitVec.ofInt 64 (-1) from rd_setX _ _ (by decide),
      show (x-y) &&& (flag + BitVec.ofInt 64 (-1)) = w from saturated x y])
  refine ⟨_, .step first (.step second (.step third (.step fourth .refl))),
    set_home ((set_home (h.setX4 _) _ _).setX4 _) _ _, ?_⟩
  unfold v u t
  rw [observe_set, observe_scratch, observe_set, observe_scratch]
  unfold Source.set
  congr 1
  funext r; by_cases eq : r.val = d <;> simp [eq, w, x, y]

/-- The unguarded scalar expansion computes the correct byte address on
all RAM indices, including the final three indices beside each boundary
where a *vector* access would fail. -/
theorem scalar_address {x : Word} (ram : Ram x.toNat) :
    (effective x).toNat = GP_VA + x.toNat * 8 ∧ index (effective x) = some x.toNat := by
  have lt := ram.1
  have eq : (effective x).toNat = GP_VA + x.toNat * 8 := by
    rw [effective, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
    unfold GP_VA; omega
  refine ⟨eq, ?_⟩
  simp only [index, eq, Nat.add_sub_cancel_left, Nat.mul_div_cancel _ (by decide : 0 < 8)]
  unfold GP_VA; rw [ite_eq_left (by omega)]

private theorem address_path (e : Env) (h : Ready s) {tail : List RInstr}
    (span : Span code pc (.slli 4 (5+a) 3 :: .add 4 4 3 :: tail)) :
    Path (native e code) pc s (pc+2) (s.setX 4 (effective (s.rd (5+a)))) 2 := by
  let t := s.setX 4 (s.rd (5+a) <<< 3)
  refine .step (issued e span s (t := t) rfl) (.step (issued e span.tail t ?_) .refl)
  change some (pc+2, t.setX 4 (t.rd 4 + t.rd 3)) = _
  unfold t
  rw [rd_setX _ _ (by decide), rd_setX_ne _ _ _ _ (by decide), h.gp, setX_setX]; rfl

/-- On a legal scalar index with no backing the fault frontier is the
actual LD/SD, never a synthetic guard or the start of the expansion. -/
theorem missing_scalar (e : Env) (h : Ready s) {op : RInstr}
    (span : Span code pc [.slli 4 (5+a) 3, .add 4 4 3, op])
    (access : (∃ d, op = .ld d 4) ∨ (∃ b, op = .sd b 4))
    (ok : Ram (s.rd (5+a)).toNat) (missing : s.vec.mem (s.rd (5+a)).toNat = none) :
    Stalled e code pc s (pc+2) (s.setX 4 (effective (s.rd (5+a)))) (.rv op) := by
  have last := span.tail.tail.head
  have eq : NativeDecode.canonical op = op := by rcases access with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
  rw [eq] at last
  refine ⟨⟨2, address_path e h span⟩, last, ?_, observe_scratch ..⟩
  rw [native, last, Option.bind_some]
  rcases access with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · rw [execute_ld, rd_setX _ _ (by decide), (scalar_address ok).2, Option.bind_some,
      show (s.setX 4 _).vec = s.vec from rfl, missing, Option.map_none]
  · rw [execute_sd, rd_setX _ _ (by decide), (scalar_address ok).2, Option.bind_some,
      show (s.setX 4 _).vec = s.vec from rfl, missing, Option.map_none]

private theorem load (e : Env) (h : Ready s) (ha : a ≤ 26)
    (span : Span code pc [.slli 4 (5+a) 3, .add 4 4 3, .ld (5+d) 4])
    (act : basic (observe s) (.ld d a) = some out) :
    ∃ t, Path (native e code) pc s (pc+3) t 3 ∧ Ready t ∧ observe t = out := by
  simp only [basic, observe_reg _ ha] at act
  split at act
  · rename_i ram
    obtain ⟨w, read, rfl⟩ := Option.map_eq_some_iff.mp act
    let t := s.setX 4 (effective (s.rd (5+a)))
    refine ⟨t.setX (5+d) w, (address_path e h span).trans (.step ?_ .refl),
      set_home (h.setX4 _) _ _, ?_⟩
    · change native e code (pc+2) t = _
      apply issued e span.tail.tail
      simp only [NativeDecode.canonical]
      rw [execute_ld, rd_setX _ _ (by decide), (scalar_address ram).2,
        Option.bind_some, show t.vec.mem _ = some w from read, Option.map_some]
    · rw [observe_set, observe_scratch]
  · contradiction

private theorem store (e : Env) (h : Ready s) (ha : a ≤ 26) (hb : b ≤ 26)
    (span : Span code pc [.slli 4 (5+a) 3, .add 4 4 3, .sd (5+b) 4])
    (act : basic (observe s) (.st a b) = some out) :
    ∃ t, Path (native e code) pc s (pc+3) t 3 ∧ Ready t ∧ observe t = out := by
  simp only [basic, observe_reg _ ha, observe_reg _ hb] at act
  split at act
  · rename_i ram
    obtain ⟨w, read, rfl⟩ := Option.map_eq_some_iff.mp act
    let t := s.setX 4 (effective (s.rd (5+a)))
    let u := { t with vec := { s.vec with mem := write s.vec.mem (s.rd (5+a)).toNat (s.rd (5+b)) } }
    have ready : Ready t := h.setX4 _
    refine ⟨u, (address_path e h span).trans (.step ?_ .refl),
      ⟨ready.cfg, ready.upper, ready.lower, ready.gp⟩, ?_⟩
    · change native e code (pc+2) t = _
      apply issued e span.tail.tail
      simp only [NativeDecode.canonical]
      rw [execute_sd, rd_setX _ _ (by decide), (scalar_address ram).2,
        Option.bind_some, show t.vec.mem _ = some w from read, Option.map_some,
        rd_setX_ne _ _ _ _ (by omega)]
      rfl
    · change Source.mk t.bank _ = _
      rw [show t.bank = s.bank from bank_setX _ _ _ (by decide)]; rfl
  · contradiction

/-- Exact retirement count of a retained scalar basic row. The caller
needs only a defined source access, never branch reach or a target result. -/
theorem basic_path (e : Env) (h : Ready s) {b : Isa.Basic} {xs : List RInstr}
    (lowered : lowerB b = .ok xs) (span : Span code pc xs)
    (act : basic (observe s) b = some out) :
    0 < xs.length ∧ ∃ t, Path (native e code) pc s (pc+xs.length) t xs.length ∧
      Ready t ∧ observe t = out := by
  cases b with
  | li d n =>
    obtain ⟨_, lt, rfl⟩ := lowerB_li lowered
    cases act
    exact ⟨liS_len_pos _ _ _ (by decide), _, literal_path e s lt span, set_home h _ _, observe_set ..⟩
  | add d a b =>
    obtain ⟨_, ha, hb, rfl⟩ := lowerB_add lowered
    rw [basic, observe_reg _ ha, observe_reg _ hb] at act
    cases act
    exact ⟨Nat.zero_lt_one, _, .step (issued e span s (t := s.setX (5+d) (s.rd (5+a) + s.rd (5+b)))
      rfl) .refl, set_home h _ _, observe_set ..⟩
  | sub d a b =>
    obtain ⟨_, ha, hb, rfl⟩ := lowerB_sub lowered
    rw [basic, observe_reg _ ha, observe_reg _ hb] at act
    cases act
    exact ⟨Nat.zero_lt_succ _, subtract e h span⟩
  | ld =>
    obtain ⟨_, ha, rfl⟩ := lowerB_ld lowered
    exact ⟨Nat.zero_lt_succ _, load e h ha span act⟩
  | st =>
    obtain ⟨ha, hb, rfl⟩ := lowerB_st lowered
    exact ⟨Nat.zero_lt_succ _, store e h ha hb span act⟩
  | fence | ldw | stw => contradiction

end FormLang.Simd.VectorMixed
