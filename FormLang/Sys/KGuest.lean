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

/-- Only the metered prefix can influence the answer. This is a functional
statement, not a claim about speculative accesses on physical hardware. -/
theorem interpret_span (m m' : Nat → Nat) (a p n g : Nat)
    (agree : ∀ j, j < min n g → m (p+j) = m' (p+j)) :
    interpret m a p n g = interpret m' a p n g := by
  induction n generalizing a p g with
  | zero => simp [interpret]
  | succ n ih =>
    cases g with
    | zero => simp [interpret]
    | succ g =>
      have first : m p = m' p := agree 0 (by omega)
      rw [interpret, interpret, first]
      cases step a (m' p) with
      | none => rfl
      | some b =>
        apply ih b (p+1) g
        intro j hj
        rw [show p+1+j = p+(j+1) by omega]
        exact agree _ (by omega)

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

private theorem dispatch_spec (s : MSt) (a p n g op : Nat)
    (h : Ready s a p n g) (ho : s.regs 18 = op) :
    ∃ t i b, Eval dispatch s t (mk i 0 0 b) ∧ i ≤ 11 ∧ b ≤ 7 ∧ t.mem = s.mem ∧
      match step a op with
      | none => t.regs 2 = 0 ∧ Output t none
      | some v => Ready t v p n g := by
  have ha := h.byte
  match op with
  | 0 => exact ⟨s, 1, 1, .ifz_z ho (eval_skip s), by decide, by decide, rfl, h⟩
  | 1 =>
    by_cases z : a = 255
    · refine ⟨_, 7, 4, recost (.ifz_nz (by change s.regs 18 ≠ 0; omega)
        (.seq .basic (.ifz_z (by simp [execB, upd, ho, h.one])
          (.seq .basic (.ifz_z (by simp [execB, upd, h.top, h.acc, z]) .basic))))) (by simp_cost),
        by decide, by decide, rfl, ?_⟩
      simp [step, z]
      constructor
      · omega
      all_goals simp [execB, upd, h.ptr, h.len, h.gas, h.ok, h.one, h.top]
    · refine ⟨_, 8, 5, recost (.ifz_nz (by change s.regs 18 ≠ 0; omega)
        (.seq .basic (.ifz_z (by simp [execB, upd, ho, h.one])
          (.seq .basic (.ifz_nz (by simp [execB, upd, h.top, h.acc]; omega) .basic))))) (by simp_cost),
        by decide, by decide, rfl, ?_⟩
      simp only [step, Nat.mod_eq_of_lt (show a+1 < 256 by omega)]
      constructor
      · omega
      all_goals simp [execB, upd, h.acc, h.ptr, h.len, h.gas, h.ok, h.one, h.top]
  | 2 =>
    by_cases z : a = 0
    · refine ⟨_, 9, 6, recost (.ifz_nz (by change s.regs 18 ≠ 0; omega)
        (.seq .basic (.ifz_nz (by simp [execB, upd, ho, h.one])
          (.seq .basic (.ifz_z (by simp [execB, upd, ho, h.one])
            (.ifz_z (by simp [execB, upd, h.acc, z]) .basic)))))) (by simp_cost),
        by decide, by decide, rfl, ?_⟩
      simp [step, z]
      constructor
      · omega
      all_goals simp [execB, upd, h.ptr, h.len, h.gas, h.ok, h.one, h.top]
    · refine ⟨_, 10, 7, recost (.ifz_nz (by change s.regs 18 ≠ 0; omega)
        (.seq .basic (.ifz_nz (by simp [execB, upd, ho, h.one])
          (.seq .basic (.ifz_z (by simp [execB, upd, ho, h.one])
            (.ifz_nz (by simp [execB, upd, h.acc, z]) .basic)))))) (by simp_cost),
        by decide, by decide, rfl, ?_⟩
      simp only [step, show (a+255)%256 = a-1 by omega]
      constructor
      · omega
      all_goals simp [execB, upd, h.acc, h.ptr, h.len, h.gas, h.ok, h.one, h.top]
  | k+3 =>
    refine ⟨_, 11, 6, recost (.ifz_nz (by change s.regs 18 ≠ 0; omega)
      (.seq .basic (.ifz_nz (by simp [execB, upd, ho, h.one])
        (.seq .basic (.ifz_nz (by simp [execB, upd, ho, h.one])
          (.seq (.seq .basic .basic) .basic)))))) (by simp_cost), by decide, by decide, rfl, ?_⟩
    exact ⟨rfl, rfl, rfl⟩

private theorem loop_spec (n : Nat) (s : MSt) (a p g : Nat) (h : Ready s a p n g) :
    ∃ t i l b, Eval loop s t (mk i l 0 b) ∧ t.mem = s.mem ∧
      Output t (interpret s.mem a p n g) ∧ l ≤ min n g ∧ i ≤ 19*l+7 ∧ b ≤ 11*l+4 := by
  induction n generalizing s a p g with
  | zero =>
    rw [loop, interpret]
    exact ⟨s, 1, 0, 1, .w_z h.len, rfl, ⟨h.ok, h.acc⟩, Nat.zero_le _, by decide, by decide⟩
  | succ n ih =>
    have nz : s.regs 2 ≠ 0 := by rw [h.len]; omega
    cases g with
    | zero =>
      rw [loop, interpret]
      refine ⟨_, 7, 0, 4, recost (.w_nz nz (.ifz_z h.gas
        (straight_eval reject rfl s)) (.w_z rfl)) (by simp_cost),
        rfl, ⟨rfl, rfl⟩, Nat.zero_le _, by decide, by decide⟩
    | succ g =>
      let v := srun fetchWord s
      have fetch : Eval fetchWord s v (mk 4 1 0 0) :=
        recost (straight_eval _ rfl s) (by simp_cost)
      have hv : Ready v a (p+1) n g := by
        change Ready (execB (.sub 3 3 16) (execB (.sub 2 2 16)
          (execB (.add 1 1 16) (execB (.ld 18 1) s)))) _ _ _ _
        constructor
        · exact h.byte
        all_goals simp [execB, upd, h.acc, h.ptr, h.len, h.gas, h.ok, h.one, h.top]
      have op : v.regs 18 = s.mem p := by rw [← h.ptr]; rfl
      obtain ⟨u, i, b, e, hi, hb, mem, post⟩ := dispatch_spec v a (p+1) n g _ hv op
      change u.mem = s.mem at mem
      have extend {t j l d} (tail : Eval loop u t (mk j l 0 d)) :
          Eval loop s t (mk (8+i+j) (1+l) 0 (4+b+d)) := by
        rw [loop] at tail ⊢
        have gn : s.regs 3 ≠ 0 := by rw [h.gas]; omega
        refine recost (.w_nz nz (.ifz_nz gn (.seq fetch e)) tail) ?_
        apply cost_ext <;> simp [brC, mk] <;> omega
      rw [interpret]
      cases hop : step a (s.mem p) with
      | none =>
        rw [hop] at post
        have stop : Eval loop u u (mk 1 0 0 1) := by
          rw [loop]; exact .w_z post.1
        exact ⟨_, _, _, _, extend stop, mem, post.2, by omega, by omega, by omega⟩
      | some x =>
        rw [hop] at post
        obtain ⟨t, j, l, d, tail, mt, out, hl, hj, hd⟩ := ih u x (p+1) g post
        rw [mem] at out
        exact ⟨_, _, _, _, extend tail, mt.trans mem, out, by omega, by omega, by omega⟩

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
  rw [guest]
  refine ⟨_, _, .seq start e, out, mem, rfl, rfl, ?_, ?_, ?_⟩ <;> simp [mk] <;> omega

theorem guest_isa (s : MSt) (byte : s.regs 0 < 256) :
    ∃ t c, Steps (compile guest) 0 s (compile guest).length t c ∧
      Contract s t c := by
  obtain ⟨t, c, e, h⟩ := guest_correct s byte
  exact ⟨t, c, compile_run e, h⟩

end FormLang.Sys.KGuest
