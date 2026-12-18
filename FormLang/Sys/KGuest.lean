import FormLang.Sys.Exec

/-!
# Gas-metered wordcode

`guest` takes a trusted byte in r0, word address in r1, length in r2 and
budget in r3. The caller supplies a stable readable span of that length.
Consumes r1..3, clobbers r16..19, returns (success, byte) in r4..5. Only the
outputs are contractual on rejection, not erasure of scratch or inputs.

The proof concerns Form statements and their abstract ISA (Nat words, total memory), not
native encoding, finite-address safety, timing isolation or hardware cycles.
Native callers must also ensure representable words and nonwrapping address
arithmetic including the one-past cursor and word-to-byte scaling. Gas is a
caller-selected instruction count for the guest, not a fixed service quota.
-/
namespace FormLang.Sys.KGuest
open Isa

def step (a : Nat) : Nat → Option Nat
  | 0 => some a
  | 1 => some ((a + 1) % 256)
  | 2 => some ((a + 255) % 256)
  | _ => none

/-- Empty programs succeed even at zero gas. No speculative fetch on exhaustion. -/
def interpret (m : Nat → Nat) (a p n gas : Nat) : Option Nat :=
  match n, gas with
  | 0, _ => some a
  | _+1, 0 => none
  | k+1, g+1 => (step a (m p)).bind fun b => interpret m b (p+1) k g

private theorem agree_succ {m m' : Nat → Nat} {p k : Nat}
    (agree : ∀ j, j < k.succ → m (p+j) = m' (p+j)) :
    m p = m' p ∧ ∀ j, j < k → m (p+1+j) = m' (p+1+j) := by
  constructor
  · simpa only [Nat.add_zero] using agree 0 (Nat.zero_lt_succ _)
  · intro j hj
    rw [Nat.add_assoc, Nat.one_add]
    exact agree j.succ (Nat.succ_lt_succ hj)

/-- Only the metered prefix can influence the answer. This is a functional
statement, not a claim about speculative accesses on physical hardware. -/
theorem interpret_span (m m' : Nat → Nat) (a p n g : Nat)
    (agree : ∀ j, j < min n g → m (p+j) = m' (p+j)) :
    interpret m a p n g = interpret m' a p n g := by
  induction n generalizing a p g with
  | zero => rw [interpret, interpret]
  | succ n ih =>
    cases g with
    | zero => rw [interpret, interpret]
    | succ g =>
      rw [Nat.succ_min_succ] at agree
      obtain ⟨first, rest⟩ := agree_succ agree
      rw [interpret, interpret, first]
      exact Option.bind_congr fun b _ => ih b (p+1) g rest

-- Statement witnesses for KernelInvoke.form. Test zero before each subtraction:
-- large opcodes must not alias bytes or depend on native saturating arithmetic.
private def reject : Stmt :=
  .seq (.seq (.basic (.li 2 0)) (.basic (.li 4 0))) (.basic (.li 5 0))

private def dispatch : Stmt :=
  .ifz 18 .skip
    (.seq (.basic (.sub 18 18 16))
      (.ifz 18
        (.seq (.basic (.sub 19 17 5))
          (.ifz 19 (.basic (.li 5 0)) (.basic (.add 5 5 16))))
        (.seq (.basic (.sub 18 18 16))
          (.ifz 18 (.ifz 5 (.basic (.li 5 255)) (.basic (.sub 5 5 16))) reject))))

private def fetchWord : Stmt :=
  .seq (.seq (.seq (.basic (.ld 18 1)) (.basic (.add 1 1 16)))
    (.basic (.sub 2 2 16))) (.basic (.sub 3 3 16))

private def loop : Stmt := .whilenz 2 (.ifz 3 reject (.seq fetchWord dispatch))

private def init : Stmt :=
  .seq (.seq (.seq (.seq (.basic (.li 16 1)) (.basic (.li 17 255)))
    (.basic (.li 4 1))) (.basic (.li 5 0))) (.basic (.add 5 0 5))

def guest : Stmt := .seq init loop

structure Output (s : MSt) (v : Option Nat) : Prop where
  status : s.regs 4 = if v.isSome then 1 else 0
  result : s.regs 5 = v.getD 0

private structure Ready (s : MSt) (a p n g : Nat) : Prop where
  byte : a < 256
  acc : s.regs 5 = a
  ptr : s.regs 1 = p
  len : s.regs 2 = n
  gas : s.regs 3 = g
  ok : s.regs 4 = 1
  one : s.regs 16 = 1
  top : s.regs 17 = 255

private theorem recost {x y : Cost Res} {c : Stmt} {s t : MSt}
    (e : Eval c s t x) (h : x = y) : Eval c s t y := h ▸ e

private theorem nonzero {x k : Nat} (h : x = k.succ) : x ≠ 0 := h ▸ Nat.succ_ne_zero _

private theorem decrement {x k one : Nat} (h : x = k.succ) (u : one = 1) : x - one = k := by
  rw [h, u, Nat.succ_sub_one]

private theorem dispatch_spec (s : MSt) (a p n g op : Nat)
    (h : Ready s a p n g) (ho : s.regs 18 = op) :
    ∃ t i b, Eval dispatch s t (mk i 0 0 b) ∧ i ≤ 11 ∧ b ≤ 7 ∧ t.mem = s.mem ∧
      match step a op with
      | none => t.regs 2 = 0 ∧ Output t none
      | some v => Ready t v p n g := by
  match op with
  | 0 => exact ⟨s, 1, 1, .ifz_z ho (eval_skip s), by decide, by decide, rfl, h⟩
  | 1 =>
    have dec := decrement ho h.one
    by_cases z : a = 255
    · subst a
      have top : s.regs 17 - s.regs 5 = 0 := by rw [h.top, h.acc]
      exact ⟨_, 7, 4, recost (.ifz_nz (nonzero ho)
        (.seq .basic (.ifz_z dec (.seq .basic (.ifz_z top .basic))))) (by simp_cost),
        by decide, by decide, rfl, ⟨by decide, rfl, h.ptr, h.len, h.gas, h.ok, h.one, h.top⟩⟩
    · have lt : a < 255 := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h.byte) z
      have below : s.regs 17 - s.regs 5 ≠ 0 := by
        rw [h.top, h.acc]
        exact Nat.ne_of_gt (Nat.sub_pos_of_lt lt)
      have acc : s.regs 5 + s.regs 16 = (a+1)%256 := by
        rw [h.acc, h.one, Nat.mod_eq_of_lt (Nat.succ_lt_succ lt)]
      exact ⟨_, 8, 5, recost (.ifz_nz (nonzero ho)
        (.seq .basic (.ifz_z dec (.seq .basic (.ifz_nz below .basic))))) (by simp_cost),
        by decide, by decide, rfl, ⟨Nat.mod_lt _ (by decide), acc, h.ptr, h.len, h.gas, h.ok, h.one, h.top⟩⟩
  | 2 =>
    have dec := decrement ho h.one
    have dec2 := decrement dec h.one
    cases a with
    | zero =>
      exact ⟨_, 9, 6, recost (.ifz_nz (nonzero ho)
        (.seq .basic (.ifz_nz (nonzero dec) (.seq .basic (.ifz_z dec2
          (.ifz_z h.acc .basic)))))) (by simp_cost),
        by decide, by decide, rfl, ⟨by decide, rfl, h.ptr, h.len, h.gas, h.ok, h.one, h.top⟩⟩
    | succ k =>
      -- For a nonzero byte k+1, adding 255 wraps to k.
      have lt : k < 256 := Nat.lt_trans (Nat.lt_succ_self k) h.byte
      have acc : s.regs 5 - s.regs 16 = (k+256)%256 := by
        rw [decrement h.acc h.one, Nat.add_mod_right, Nat.mod_eq_of_lt lt]
      exact ⟨_, 10, 7, recost (.ifz_nz (nonzero ho)
        (.seq .basic (.ifz_nz (nonzero dec) (.seq .basic (.ifz_z dec2
          (.ifz_nz (nonzero h.acc) .basic)))))) (by simp_cost),
        by decide, by decide, rfl, ⟨Nat.mod_lt _ (by decide), acc, h.ptr, h.len, h.gas, h.ok, h.one, h.top⟩⟩
  | k+3 =>
    have dec := decrement ho h.one
    have dec2 := decrement dec h.one
    exact ⟨_, 11, 6, recost (.ifz_nz (nonzero ho)
      (.seq .basic (.ifz_nz (nonzero dec) (.seq .basic (.ifz_nz (nonzero dec2)
        (.seq (.seq .basic .basic) .basic)))))) (by simp_cost), by decide, by decide, rfl, ⟨rfl, rfl, rfl⟩⟩

private theorem fetch_spec {s : MSt} {a p n g : Nat} (h : Ready s a p n.succ g.succ) :
    ∃ v, Eval fetchWord s v (mk 4 1 0 0) ∧ Ready v a (p+1) n g ∧
      v.regs 18 = s.mem p ∧ v.mem = s.mem := by
  have ptr : s.regs 1 + s.regs 16 = p+1 := by rw [h.ptr, h.one]
  have len := decrement h.len h.one
  have gas := decrement h.gas h.one
  exact ⟨_, recost (straight_eval fetchWord rfl s) (by simp_cost),
    ⟨h.byte, h.acc, ptr, len, gas, h.ok, h.one, h.top⟩, congrArg s.mem h.ptr, rfl⟩

-- The two loop branches and two gas-test branches surround the fetch and dispatch.
private theorem step_cost (fetch body tail : Nat) :
    1 + (1 + (fetch+body) + 1) + 1 + tail = 4+fetch+body+tail := by
  rw [Nat.add_comm _ 1, Nat.add_comm _ 1]
  simp only [← Nat.add_assoc]

-- Charge one fetch and dispatch against the same per-load rate as the tail.
private theorem step_bound (fixed : Nat) {x y limit l base : Nat}
    (head : x ≤ limit) (tail : y ≤ (fixed+limit)*l+base) :
    fixed+x+y ≤ (fixed+limit)*(1+l)+base := by
  rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc (fixed+limit)]
  exact Nat.add_le_add (Nat.add_le_add_left head fixed) tail

private theorem loop_spec (n : Nat) (s : MSt) (a p g : Nat) (h : Ready s a p n g) :
    ∃ t i l b, Eval loop s t (mk i l 0 b) ∧ t.mem = s.mem ∧
      Output t (interpret s.mem a p n g) ∧ l ≤ min n g ∧ i ≤ 19*l+7 ∧ b ≤ 11*l+4 := by
  induction n generalizing s a p g with
  | zero =>
    rw [loop, interpret]
    exact ⟨s, 1, 0, 1, .w_z h.len, rfl, ⟨h.ok, h.acc⟩, Nat.zero_le _, by decide, by decide⟩
  | succ n ih =>
    have nz := nonzero h.len
    cases g with
    | zero =>
      rw [loop, interpret]
      exact ⟨_, 7, 0, 4, recost (.w_nz nz (.ifz_z h.gas
        (straight_eval reject rfl s)) (.w_z rfl)) (by simp_cost),
        rfl, ⟨rfl, rfl⟩, Nat.zero_le _, by decide, by decide⟩
    | succ g =>
      obtain ⟨v, fetch, hv, op, mv⟩ := fetch_spec h
      obtain ⟨u, i, b, e, hi, hb, mu, post⟩ := dispatch_spec v a (p+1) n g _ hv op
      have mem := mu.trans mv
      -- Rejection leaves a zero-length tail. Otherwise use the induction hypothesis.
      have rest : ∃ t j l d, Eval loop u t (mk j l 0 d) ∧ t.mem = s.mem ∧
          Output t (interpret s.mem a p n.succ g.succ) ∧ l ≤ min n g ∧ j ≤ 19*l+7 ∧ d ≤ 11*l+4 := by
        rw [interpret]
        cases hop : step a (s.mem p) with
        | none =>
          rw [hop] at post
          exact ⟨u, 1, 0, 1, .w_z post.1, mem, post.2, Nat.zero_le _, by decide, by decide⟩
        | some x =>
          rw [hop] at post
          obtain ⟨t, j, l, d, tail, mt, out, bounds⟩ := ih u x (p+1) g post
          rw [mem] at out
          exact ⟨_, _, _, _, tail, mt.trans mem, out, bounds⟩
      obtain ⟨t, j, l, d, tail, mt, out, hl, hj, hd⟩ := rest
      refine ⟨t, 8+i+j, 1+l, 4+b+d, ?_, mt, out, ?_, step_bound 8 hi hj, step_bound 4 hb hd⟩
      · exact recost (.w_nz nz (.ifz_nz (nonzero h.gas) (.seq fetch e)) tail)
          (cost_ext (step_cost 4 i j) rfl rfl (step_cost 0 b d) rfl)
      · rw [Nat.one_add, Nat.succ_min_succ]
        exact Nat.succ_le_succ hl

structure Contract (s t : MSt) (c : Cost Res) : Prop where
  output : Output t (interpret s.mem (s.regs 0) (s.regs 1) (s.regs 2) (s.regs 3))
  memory : t.mem = s.mem
  stores : c.get .store = 0
  flushes : c.get .flush = 0
  loads : c.get .load ≤ min (s.regs 2) (s.regs 3)
  instructions : c.get .instr ≤ 19 * c.get .load + 12
  branches : c.get .branch ≤ 11 * c.get .load + 4

/-- Total execution, including invalid words, empty spans and exhaustion. -/
theorem guest_correct (s : MSt) (byte : s.regs 0 < 256) :
    ∃ t c, Eval guest s t c ∧ Contract s t c := by
  let v := srun init s
  have start : Eval init s v (mk 5 0 0 0) :=
    recost (straight_eval _ rfl s) (by simp_cost)
  have h : Ready v (s.regs 0) (s.regs 1) (s.regs 2) (s.regs 3) :=
    ⟨byte, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨t, i, l, b, e, mem, out, hl, hi, hb⟩ := loop_spec _ _ _ _ _ h
  have run : Eval guest s t (mk (i+5) l 0 b) :=
    recost (.seq start e) (cost_ext (Nat.add_comm 5 i) (Nat.zero_add l) rfl (Nat.zero_add b) rfl)
  exact ⟨_, _, run, out, mem, rfl, rfl, hl, Nat.add_le_add_right hi 5, hb⟩

theorem guest_isa (s : MSt) (byte : s.regs 0 < 256) :
    ∃ t c, Steps (compile guest) 0 s (compile guest).length t c ∧
      Contract s t c := by
  obtain ⟨t, c, e, h⟩ := guest_correct s byte
  exact ⟨t, c, compile_run e, h⟩

end FormLang.Sys.KGuest
