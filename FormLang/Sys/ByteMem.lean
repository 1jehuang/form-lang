import FormLang.Sys.Examples

/-!
# Byte-addressed `Sys` memory with access widths and alignment (gap G10)

* `BSt`: registers plus a **byte-addressed** memory. Well-formed memories hold
  bytes (`WF`: every cell `< 256`).
* `BBasic.ld w sc rd ra` / `BBasic.st w sc ra rs`: little-endian 8/16/32/64-bit
  accesses at byte address `sc * regs ra` (`sc` is an x86 SIB-style scale).
  Loads zero-extend, stores keep the low `w` bytes.
* Alignment: an access whose address is not a multiple of its width has no
  `BEval` derivation (`misaligned_stuck`). This is a precondition, not a claim
  about what hardware does on a misaligned access: those worlds are left open.
* `lower`: word programs (`Stmt` without inline `asm`) become byte programs by
  turning every word `ld`/`st` into a 64-bit access with scale 8, so word `a`
  is the 8-byte stride `[8a, 8a+8)`. Lowered accesses are always aligned.
* `bulkCopy8 = lower (gen bulkCopy)`. `bulkCopy8_spec`: byte-exact copy of
  `8n` bytes at exactly the word cost `bulkCost n`. `bulkCopy8_words`: the
  64-bit word view satisfies the same postcondition as `bulkCopy_spec`.
* `frameZero`: zeroes 4096 bytes with 512 aligned 64-bit stores.
  `frameZero_spec`: exact result for every state with an 8-aligned base, cost
  exactly 2566 instructions, 0 loads, 512 stores, 1025 branches, 0 flushes.

* Generic lowering simulation: `lower_sim`. For **every** word program that
  lowers and every run of it whose stores write values below `2^64` (`GEval Fit64`,
  a necessary precondition), the lowered byte program runs from any byte state
  representing the start (`BRel`) to one representing the result, at exactly
  the same cost. `lower_sim_unique`: that is the only byte run.
* Sub-word accesses: ISA `ldw`/`stw` (byte address, 1/2/4 bytes, bytes of the
  little-endian word view) lower to scale-1 `w8`/`w16`/`w32` accesses.
  `rdLE_sub`, `rdLE_wrLE_sub`: an aligned sub-word access is `getB`/`putB` on the
  word view, so `lower_sim` covers them under the alignment guard in `Fit64`.
* ISA compile: `raise` reads a byte program with 64-bit scale-8 and sub-word
  scale-1 accesses back as a word program (`lower_raise`), `bcompile = compile ∘ raise`,
  `bcompile_correct`. `bcompile_bulkCopy8`, `bcompile_frameZero8`; the x86 side
  is `Backend.X64Sys`.
* `frameZero8 = lower frameZeroW` (word base): `frameZero8_spec` (proved through
  `lower_sim`), `frameZero8_eq_frameZero` (same memory and cost as `frameZero`
  from byte base `8q`).

Costs count instructions and accesses in the abstract `Res` model, one per
access regardless of width. They are not cycle guarantees.
-/

set_option linter.deprecated false

namespace FormLang.Sys.ByteMem
open FormLang.Isa FormLang.Sys

/-! ## Widths, alignment, little-endian access -/

inductive Width | w8 | w16 | w32 | w64 deriving DecidableEq, Repr

def Width.bytes : Width → Nat | .w8 => 1 | .w16 => 2 | .w32 => 4 | .w64 => 8

def Aligned (w : Width) (a : Nat) : Prop := a % w.bytes = 0

instance (w : Width) (a : Nat) : Decidable (Aligned w a) :=
  inferInstanceAs (Decidable (_ = _))

/-- Little-endian read of `k` bytes starting at `a`. -/
def rdLE : Nat → (Nat → Nat) → Nat → Nat
  | 0, _, _ => 0
  | k + 1, m, a => m a % 256 + 256 * rdLE k m (a + 1)

/-- Little-endian write of the low `k` bytes of `v` starting at `a`. -/
def wrLE : Nat → (Nat → Nat) → Nat → Nat → (Nat → Nat)
  | 0, m, _, _ => m
  | k + 1, m, a, v => upd (wrLE k m (a + 1) (v / 256)) a (v % 256)

theorem rdLE_lt (k : Nat) (m : Nat → Nat) (a : Nat) : rdLE k m a < 256 ^ k := by
  induction k generalizing a with
  | zero => simp [rdLE]
  | succ k ih => have := ih (a + 1); have := Nat.mod_lt (m a) (by decide : 256 > 0)
                 simp only [rdLE, Nat.pow_succ]; generalize 256 ^ k = P at *; omega

/-- A read only depends on the `k` bytes it covers. -/
theorem rdLE_congr (k : Nat) (m m' : Nat → Nat) (a : Nat)
    (h : ∀ x, a ≤ x → x < a + k → m x = m' x) : rdLE k m a = rdLE k m' a := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    simp only [rdLE]; rw [h a (by omega) (by omega), ih (a + 1) (fun x h1 h2 => h x (by omega) (by omega))]

/-- Reads of equal byte windows are equal. -/
theorem rdLE_shift (k : Nat) (m m' : Nat → Nat) (a b : Nat)
    (h : ∀ i, i < k → m (a + i) = m' (b + i)) : rdLE k m a = rdLE k m' b := by
  induction k generalizing a b with
  | zero => rfl
  | succ k ih =>
    simp only [rdLE]
    rw [show m a = m' b by simpa using h 0 (by omega),
      ih (a + 1) (b + 1) (fun i hi => by
        have := h (i + 1) (by omega); rwa [show a + (i + 1) = a + 1 + i by omega,
          show b + (i + 1) = b + 1 + i by omega] at this)]

/-- Bytes written by `wrLE`, outside unchanged. -/
theorem wrLE_at (k : Nat) (m : Nat → Nat) (a v x : Nat) :
    wrLE k m a v x = if a ≤ x ∧ x < a + k then v / 256 ^ (x - a) % 256 else m x := by
  induction k generalizing a v with
  | zero => simp [wrLE]; omega
  | succ k ih =>
    simp only [wrLE, upd, ih]
    by_cases hx : x = a
    · subst hx; simp
    · simp only [hx, if_false]
      by_cases hr : a + 1 ≤ x ∧ x < a + 1 + k
      · rw [if_pos hr, if_pos (by omega)]
        obtain ⟨d, rfl⟩ : ∃ d, x = a + 1 + d := ⟨x - (a + 1), by omega⟩
        rw [show a + 1 + d - (a + 1) = d by omega, show a + 1 + d - a = d + 1 by omega,
          Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
      · rw [if_neg hr, if_neg (by omega)]

/-- Copy of `k` bytes: storing what was loaded from `s` puts `s`'s bytes at `d`. -/
theorem wrLE_rdLE (k : Nat) (m m0 : Nat → Nat) (d s x : Nat) :
    wrLE k m d (rdLE k m0 s) x = if d ≤ x ∧ x < d + k then m0 (s + (x - d)) % 256 else m x := by
  induction k generalizing d s with
  | zero => simp [wrLE]; omega
  | succ k ih =>
    simp only [wrLE, rdLE, upd]
    have h1 : (m0 s % 256 + 256 * rdLE k m0 (s + 1)) / 256 = rdLE k m0 (s + 1) := by omega
    have h2 : (m0 s % 256 + 256 * rdLE k m0 (s + 1)) % 256 = m0 s % 256 := by omega
    rw [h1, h2, ih]
    by_cases hx : x = d
    · subst hx; simp
    · simp only [hx, if_false]
      by_cases hr : d + 1 ≤ x ∧ x < d + 1 + k
      · rw [if_pos hr, if_pos (by omega)]; congr 2; omega
      · rw [if_neg hr, if_neg (by omega)]

/-- Storing zero clears exactly the covered bytes. -/
theorem wrLE_zero (k : Nat) (m : Nat → Nat) (a x : Nat) :
    wrLE k m a 0 x = if a ≤ x ∧ x < a + k then 0 else m x := by
  rw [wrLE_at]; split <;> simp

/-- Read-after-write: a `k`-byte store is read back modulo `256^k`. -/
theorem rdLE_wrLE (k : Nat) (m : Nat → Nat) (a v : Nat) :
    rdLE k (wrLE k m a v) a = v % 256 ^ k := by
  induction k generalizing a v with
  | zero => simp [rdLE, Nat.mod_one]
  | succ k ih =>
    simp only [rdLE, wrLE, upd, if_pos]
    rw [rdLE_congr k _ (wrLE k m (a + 1) (v / 256)) (a + 1) (fun x h1 _ => by simp [upd]; omega),
      ih, Nat.pow_succ, Nat.mul_comm (256 ^ k) 256, Nat.mod_mul]
    simp

/-! ## Machine state and instructions -/

structure BSt where
  regs : Nat → Nat
  /-- Byte-addressed memory. -/
  mem : Nat → Nat

/-- Every memory cell holds a byte. -/
def WF (m : Nat → Nat) : Prop := ∀ x, m x < 256

inductive BBasic where
  | li (rd n : Nat)
  | add (rd a b : Nat)
  | sub (rd a b : Nat)
  /-- `rd := zero-extended w-load at byte address sc * regs ra`. -/
  | ld (w : Width) (sc rd ra : Nat)
  /-- Store the low `w` bytes of `rs` at byte address `sc * regs ra`. -/
  | st (w : Width) (sc ra rs : Nat)
  | fence

/-- The alignment precondition of an instruction. -/
def BBasic.ok : BBasic → BSt → Prop
  | .ld w sc _ ra, s => Aligned w (sc * s.regs ra)
  | .st w sc ra _, s => Aligned w (sc * s.regs ra)
  | _, _ => True

def bexec : BBasic → BSt → BSt
  | .li rd n, s => { s with regs := upd s.regs rd n }
  | .add rd a b, s => { s with regs := upd s.regs rd (s.regs a + s.regs b) }
  | .sub rd a b, s => { s with regs := upd s.regs rd (s.regs a - s.regs b) }
  | .ld w sc rd ra, s => { s with regs := upd s.regs rd (rdLE w.bytes s.mem (sc * s.regs ra)) }
  | .st w sc ra rs, s => { s with mem := wrLE w.bytes s.mem (sc * s.regs ra) (s.regs rs) }
  | .fence, s => s

/-- One instruction per access, of any width (same counts as `bcost`). -/
def bbcost : BBasic → Cost Res
  | .ld .. => mk 1 1 0 0
  | .st .. => mk 1 0 1 0
  | .fence => mk 1 0 0 0 1
  | _ => mk 1 0 0 0

/-- Stores keep memory well formed. -/
theorem bexec_wf (b : BBasic) (s : BSt) (h : WF s.mem) : WF (bexec b s).mem := by
  intro x; cases b <;> simp only [bexec] <;> try exact h x
  rw [wrLE_at]; split
  · exact Nat.mod_lt _ (by decide)
  · exact h x

inductive BStmt where
  | basic (b : BBasic)
  | seq (s t : BStmt)
  | ifz (r : Nat) (s t : BStmt)
  | whilenz (r : Nat) (s : BStmt)

/-- Big-step semantics with exact cost. Misaligned accesses are stuck. -/
inductive BEval : BStmt → BSt → BSt → Cost Res → Prop where
  | basic {b st} : b.ok st → BEval (.basic b) st (bexec b st) (bbcost b)
  | seq {s t st st1 st2 c1 c2} : BEval s st st1 c1 → BEval t st1 st2 c2 →
      BEval (.seq s t) st st2 (c1 + c2)
  | ifz_z {r s t st st' c} : st.regs r = 0 → BEval s st st' c → BEval (.ifz r s t) st st' (brC + c)
  | ifz_nz {r s t st st' c} : st.regs r ≠ 0 → BEval t st st' c →
      BEval (.ifz r s t) st st' (brC + c + brC)
  | w_z {r s st} : st.regs r = 0 → BEval (.whilenz r s) st st brC
  | w_nz {r s st st1 st2 c1 c2} : st.regs r ≠ 0 → BEval s st st1 c1 →
      BEval (.whilenz r s) st1 st2 c2 → BEval (.whilenz r s) st st2 (brC + c1 + brC + c2)

/-- A misaligned access has no run. -/
theorem misaligned_stuck {b : BBasic} {st st' : BSt} {c : Cost Res} (h : ¬ b.ok st) :
    ¬ BEval (.basic b) st st' c := by
  intro e; cases e; contradiction

example : ¬ BEval (.basic (.ld .w32 1 0 1)) ⟨fun _ => 2, fun _ => 0⟩ st' c :=
  misaligned_stuck (by simp [BBasic.ok, Aligned, Width.bytes])
example : BBasic.ok (.ld .w16 1 0 1) ⟨fun _ => 2, fun _ => 0⟩ := by
  simp [BBasic.ok, Aligned, Width.bytes]

/-- Big-step runs are deterministic. -/
theorem BEval.det {s : BStmt} {st a b : BSt} {c d : Cost Res}
    (h1 : BEval s st a c) (h2 : BEval s st b d) : a = b ∧ c = d := by
  induction h1 generalizing b d with
  | basic => cases h2; exact ⟨rfl, rfl⟩
  | seq _ _ ih1 ih2 =>
    cases h2 with
    | seq e1 e2 => obtain ⟨rfl, rfl⟩ := ih1 e1; obtain ⟨rfl, rfl⟩ := ih2 e2; exact ⟨rfl, rfl⟩
  | ifz_z hr _ ih =>
    cases h2 with
    | ifz_z _ e => obtain ⟨rfl, rfl⟩ := ih e; exact ⟨rfl, rfl⟩
    | ifz_nz h _ => exact absurd hr h
  | ifz_nz hr _ ih =>
    cases h2 with
    | ifz_z h _ => exact absurd h hr
    | ifz_nz _ e => obtain ⟨rfl, rfl⟩ := ih e; exact ⟨rfl, rfl⟩
  | w_z hr =>
    cases h2 with
    | w_z => exact ⟨rfl, rfl⟩
    | w_nz h _ _ => exact absurd hr h
  | w_nz hr _ _ ih1 ih2 =>
    cases h2 with
    | w_z h => exact absurd h hr
    | w_nz _ e1 e2 => obtain ⟨rfl, rfl⟩ := ih1 e1; obtain ⟨rfl, rfl⟩ := ih2 e2; exact ⟨rfl, rfl⟩

/-! ## Straight-line code and the exact loop rule -/

def bsrun : BStmt → BSt → BSt
  | .basic b, st => bexec b st
  | .seq s t, st => bsrun t (bsrun s st)
  | _, st => st

def bscost : BStmt → Cost Res
  | .basic b => bbcost b
  | .seq s t => bscost s + bscost t
  | _ => 0

/-- Loop-free code whose every access is aligned along the run. -/
def BOk : BStmt → BSt → Prop
  | .basic b, st => b.ok st
  | .seq s t, st => BOk s st ∧ BOk t (bsrun s st)
  | _, _ => False

theorem bstraight_eval : ∀ (s : BStmt) (st : BSt), BOk s st → BEval s st (bsrun s st) (bscost s)
  | .basic _, _, h => .basic h
  | .seq s t, st, h => .seq (bstraight_eval s st h.1) (bstraight_eval t _ h.2)
  | .ifz .., _, h => h.elim
  | .whilenz .., _, h => h.elim

theorem bwhile_exact {r : Nat} {body : BStmt} {c : Cost Res} (I : Nat → BSt → Prop)
    (h0 : ∀ st, I 0 st → st.regs r = 0)
    (hs : ∀ k st, I (k + 1) st → st.regs r ≠ 0 ∧ ∃ st', BEval body st st' c ∧ I k st') :
    ∀ n st, I n st → ∃ st', BEval (.whilenz r body) st st' (nsm n (brC + c + brC) + brC) ∧ I 0 st' := by
  intro n
  induction n with
  | zero => intro st h; exact ⟨st, by rw [nsm, Cost.zero_add]; exact .w_z (h0 st h), h⟩
  | succ n ih =>
    intro st h
    obtain ⟨hnz, st1, hb, h1⟩ := hs n st h
    obtain ⟨st2, hw, h2⟩ := ih st1 h1
    refine ⟨st2, ?_, h2⟩
    have := BEval.w_nz hnz hb hw
    simpa [nsm, Cost.add_assoc] using this

/-! ## Sub-word accesses as digits of the word view -/

/-- Reads split at any byte boundary. -/
theorem rdLE_add (i j : Nat) (m : Nat → Nat) (a : Nat) :
    rdLE (i + j) m a = rdLE i m a + 256 ^ i * rdLE j m (a + i) := by
  induction i generalizing a with
  | zero => simp [rdLE]
  | succ i ih =>
    rw [show i + 1 + j = (i + j) + 1 by omega]
    simp only [rdLE, ih (a + 1), Nat.pow_succ, show a + 1 + i = a + (i + 1) by omega]
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 256 (256 ^ i)]; omega

/-- A word as low part, middle `k` bytes at offset `o`, and high part. -/
theorem getB_split (lo mid hi P K : Nat) (hP : 0 < P) (hlo : lo < P) (hmid : mid < K) :
    (lo + P * (mid + K * hi)) / P % K = mid := by
  rw [Nat.add_mul_div_left _ _ hP, Nat.div_eq_of_lt hlo, Nat.zero_add, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hmid]

/-- An aligned sub-word access lies inside one 8-byte word. -/
theorem sw_inside (k : SW) (x : Nat) (h : x % k.bytes = 0) : x % 8 + k.bytes ≤ 8 := by
  cases k <;> simp [SW.bytes] at * <;> omega

/-- The bytes of word `x / 8` around the `k`-byte window at `x`. -/
theorem rdLE_window (k : SW) (m : Nat → Nat) (x : Nat) (h : x % k.bytes = 0) :
    rdLE 8 m (8 * (x / 8)) = rdLE (x % 8) m (8 * (x / 8)) + 256 ^ (x % 8) *
      (rdLE k.bytes m x + 256 ^ k.bytes * rdLE (8 - x % 8 - k.bytes) m (x + k.bytes)) := by
  have hi := sw_inside k x h
  have e := rdLE_add (x % 8) (k.bytes + (8 - x % 8 - k.bytes)) m (8 * (x / 8))
  rw [show x % 8 + (k.bytes + (8 - x % 8 - k.bytes)) = 8 by omega, rdLE_add,
    show 8 * (x / 8) + x % 8 = x by omega] at e
  exact e

/-- **Aligned sub-word load = digits of the word view.** -/
theorem rdLE_sub (k : SW) (m : Nat → Nat) (x : Nat) (h : x % k.bytes = 0) :
    rdLE k.bytes m x = getB (rdLE 8 m (8 * (x / 8))) (x % 8) k.bytes := by
  rw [rdLE_window k m x h, getB]
  exact ((getB_split _ _ _ _ _ (Nat.pow_pos (by decide)) (rdLE_lt _ _ _)
    (rdLE_lt _ _ _))).symm

/-- **Aligned sub-word store = `putB` on the word view.** -/
theorem rdLE_wrLE_sub (k : SW) (m : Nat → Nat) (x v a : Nat) (h : x % k.bytes = 0) :
    rdLE 8 (wrLE k.bytes m x v) (8 * a) =
      if a = x / 8 then putB (rdLE 8 m (8 * a)) (x % 8) k.bytes v else rdLE 8 m (8 * a) := by
  have hi := sw_inside k x h
  split
  · next e =>
    subst e
    rw [rdLE_window k _ x h, rdLE_window k m x h, rdLE_wrLE]
    rw [rdLE_congr (x % 8) (wrLE k.bytes m x v) m _ (fun y h1 h2 => by rw [wrLE_at, if_neg (by omega)]),
      rdLE_congr (8 - x % 8 - k.bytes) (wrLE k.bytes m x v) m _
        (fun y h1 h2 => by rw [wrLE_at, if_neg (by omega)])]
    have hm := (getB_split (rdLE (x % 8) m (8 * (x / 8))) (rdLE k.bytes m x)
      (rdLE (8 - x % 8 - k.bytes) m (x + k.bytes)) (256 ^ (x % 8)) (256 ^ k.bytes)
      (Nat.pow_pos (by decide)) (rdLE_lt _ _ _) (rdLE_lt _ _ _))
    unfold putB getB
    rw [hm]
    generalize rdLE (x % 8) m (8 * (x / 8)) = lo
    generalize rdLE k.bytes m x = mid
    generalize rdLE (8 - x % 8 - k.bytes) m (x + k.bytes) = hi
    generalize 256 ^ (x % 8) = P
    generalize 256 ^ k.bytes = K
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm mid P, Nat.mul_comm (v % K) P]
    omega
  · next e =>
    apply rdLE_congr; intro y h1 h2; rw [wrLE_at, if_neg (by omega)]

/-! ## Lowering word programs to 8-byte strides -/

def _root_.FormLang.Isa.SW.width : SW → Width | .b1 => .w8 | .b2 => .w16 | .b4 => .w32

@[simp] theorem _root_.FormLang.Isa.SW.width_bytes (k : SW) : k.width.bytes = k.bytes := by cases k <;> rfl

/-- Word `ld`/`st` become 64-bit accesses with scale 8; sub-word `ldw`/`stw` (byte
addresses) become `w`-byte accesses with scale 1; the rest is unchanged. -/
def lowerB : Basic → BBasic
  | .li rd n => .li rd n
  | .add rd a b => .add rd a b
  | .sub rd a b => .sub rd a b
  | .ld rd ra => .ld .w64 8 rd ra
  | .st ra rs => .st .w64 8 ra rs
  | .fence => .fence
  | .ldw k rd ra => .ld k.width 1 rd ra
  | .stw k ra rs => .st k.width 1 ra rs

/-- Inline machine code (`asm`) is not lowered, except the empty block. -/
def lower : Stmt → Option BStmt
  | .basic b => some (.basic (lowerB b))
  | .seq s (.asm []) => lower s
  | .seq s t => do return .seq (← lower s) (← lower t)
  | .ifz r s t => do return .ifz r (← lower s) (← lower t)
  | .whilenz r s => do return .whilenz r (← lower s)
  | .asm _ => none

/-- Lowering preserves per-instruction cost. -/
theorem lowerB_cost (b : Basic) : bbcost (lowerB b) = bcost b := by cases b <;> rfl

/-- Sub-word accesses are aligned to their width (no constraint on other instructions). -/
def SubAligned : Basic → (Nat → Nat) → Prop
  | .ldw k _ ra, r => r ra % k.bytes = 0
  | .stw k ra _, r => r ra % k.bytes = 0
  | _, _ => True

/-- Lowered word accesses are always aligned; sub-word accesses are aligned when
their byte address is. -/
theorem lowerB_ok (b : Basic) (st : BSt) (h : SubAligned b st.regs) : (lowerB b).ok st := by
  cases b <;> simp_all [lowerB, SubAligned, BBasic.ok, Aligned, Nat.mul_mod_right] <;>
    simp [Width.bytes]

/-- The 64-bit word view of a byte memory: word `a` is bytes `[8a, 8a+8)`. -/
def wordView (m : Nat → Nat) (a : Nat) : Nat := rdLE 8 m (8 * a)

/-! ## `bulkCopy` lowered -/

def body8 : BStmt :=
  .seq (.seq (.seq (.seq (.basic (.ld .w64 8 21 20)) (.basic (.st .w64 8 19 21)))
    (.basic (.add 19 19 16))) (.basic (.add 20 20 16))) (.basic (.sub 18 18 16))

def prelude8 : BStmt :=
  .seq (.seq (.seq (.seq (.basic (.li 16 1)) (.basic (.li 17 0))) (.basic (.add 18 2 17)))
    (.basic (.add 19 0 17))) (.basic (.add 20 1 17))

def bulkCopy8 : BStmt := .seq prelude8 (.whilenz 18 body8)

/-- `bulkCopy8` is exactly the lowering of the emitted `bulkCopy` code. -/
theorem lower_bulkCopy : lower (gen Examples.bulkCopy) = some bulkCopy8 := by
  rw [Examples.bulkCopy_code]; rfl

theorem bscost_body8 : bscost body8 = scost Examples.body := rfl
theorem bscost_prelude8 : bscost prelude8 = scost Examples.prelude := rfl

/-- Byte-level copied prefix. -/
def Copied (m0 : Nat → Nat) (dst src len : Nat) (mem : Nat → Nat) : Prop :=
  ∀ x, mem x = if dst ≤ x ∧ x < dst + len then m0 (src + (x - dst)) else m0 x

def Inv (m0 : Nat → Nat) (dst src n : Nat) (k : Nat) (st : BSt) : Prop :=
  k ≤ n ∧ st.regs 16 = 1 ∧ st.regs 18 = k ∧ st.regs 19 = dst + (n - k) ∧
    st.regs 20 = src + (n - k) ∧ Copied m0 (8 * dst) (8 * src) (8 * (n - k)) st.mem

theorem body8_step (m0 : Nat → Nat) (hwf : WF m0) (dst src n k : Nat) (st : BSt)
    (hdis : src + n ≤ dst ∨ dst + n ≤ src) (h : Inv m0 dst src n (k + 1) st) :
    st.regs 18 ≠ 0 ∧ BOk body8 st ∧ Inv m0 dst src n k (bsrun body8 st) := by
  obtain ⟨hk, h16, h18, h19, h20, hc⟩ := h
  refine ⟨by omega, ?_, ?_⟩
  · simp [BOk, body8, bsrun, bexec, BBasic.ok, Aligned, Width.bytes, upd, Nat.mul_mod_right]
  have hm : (bsrun body8 st).mem = wrLE 8 st.mem (8 * (dst + (n - (k + 1))))
      (rdLE 8 st.mem (8 * (src + (n - (k + 1))))) := by
    simp [bsrun, body8, bexec, upd, h19, h20, Width.bytes]
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩
  · simp [bsrun, body8, bexec, upd, h16]
  · simp [bsrun, body8, bexec, upd, h16, h18]
  · simp [bsrun, body8, bexec, upd, h16, h19]; omega
  · simp [bsrun, body8, bexec, upd, h16, h20]; omega
  intro x
  rw [hm, wrLE_rdLE]
  simp only [Copied] at hc
  rw [hc, hc]
  by_cases h1 : 8 * (dst + (n - (k + 1))) ≤ x ∧ x < 8 * (dst + (n - (k + 1))) + 8
  · rw [if_pos h1, if_neg (by omega), if_pos (by omega), Nat.mod_eq_of_lt (hwf _)]
    congr 1; omega
  · rw [if_neg h1]
    by_cases h2 : 8 * dst ≤ x ∧ x < 8 * dst + 8 * (n - (k + 1))
    · rw [if_pos h2, if_pos (by omega)]
    · rw [if_neg h2, if_neg (by omega)]

/-- **Lowered bulk copy, for every `n`.** Word arguments `r0 = dst`, `r1 = src`,
`r2 = n` address the byte ranges `[8dst, 8dst+8n)` and `[8src, 8src+8n)`. With
disjoint ranges and a well-formed memory the loop terminates, copies those
bytes exactly, leaves every other byte unchanged, and costs exactly the word
cost `bulkCost n`. -/
theorem bulkCopy8_spec (st : BSt) (hwf : WF st.mem) (hdis : st.regs 1 + st.regs 2 ≤ st.regs 0 ∨
      st.regs 0 + st.regs 2 ≤ st.regs 1) :
    ∃ st', BEval bulkCopy8 st st' (Examples.bulkCost (st.regs 2)) ∧
      ∀ x, st'.mem x = if 8 * st.regs 0 ≤ x ∧ x < 8 * st.regs 0 + 8 * st.regs 2
        then st.mem (8 * st.regs 1 + (x - 8 * st.regs 0)) else st.mem x := by
  generalize hn : st.regs 2 = n at hdis ⊢
  generalize hd : st.regs 0 = dst at hdis ⊢
  generalize hs : st.regs 1 = src at hdis ⊢
  have hp := bstraight_eval prelude8 st (by simp [BOk, prelude8, BBasic.ok])
  have h0 : Inv st.mem dst src n n (bsrun prelude8 st) := by
    simp only [Inv, bsrun, prelude8, bexec, upd]
    refine ⟨Nat.le_refl _, by simp, by simp [hn], by simp [hd], by simp [hs], ?_⟩
    intro x; simp; intro _ _; omega
  obtain ⟨st', hev, hinv⟩ := bwhile_exact (r := 18) (body := body8) (c := bscost body8)
    (Inv st.mem dst src n)
    (fun st h => by obtain ⟨_, _, h18, _⟩ := h; exact h18)
    (fun k st1 h => by
      obtain ⟨hnz, hok, hi⟩ := body8_step st.mem hwf dst src n k st1 hdis h
      exact ⟨hnz, _, bstraight_eval body8 st1 hok, hi⟩) n _ h0
  refine ⟨st', ?_, ?_⟩
  · exact BEval.seq hp hev
  · intro x; have := hinv.2.2.2.2.2 x; simpa using this

/-- The 64-bit word view obeys the postcondition of `bulkCopy_spec`. -/
theorem bulkCopy8_words (st : BSt) (hwf : WF st.mem) (hdis : st.regs 1 + st.regs 2 ≤ st.regs 0 ∨
      st.regs 0 + st.regs 2 ≤ st.regs 1) :
    ∃ st', BEval bulkCopy8 st st' (Examples.bulkCost (st.regs 2)) ∧
      ∀ j, wordView st'.mem j = if st.regs 0 ≤ j ∧ j < st.regs 0 + st.regs 2
        then wordView st.mem (st.regs 1 + (j - st.regs 0)) else wordView st.mem j := by
  obtain ⟨st', he, hm⟩ := bulkCopy8_spec st hwf hdis
  refine ⟨st', he, fun j => ?_⟩
  unfold wordView
  split
  · exact rdLE_shift 8 st'.mem st.mem _ _ (fun i hi => by rw [hm, if_pos (by omega)]; congr 1; omega)
  · exact rdLE_congr 8 st'.mem st.mem _ (fun x h1 h2 => by rw [hm, if_neg (by omega)])

/-! ## `frameZero`: 4096 bytes -/

/-- `r0` = byte address. Zeroes `n` 64-bit words at `[r0, r0 + 8n)`. -/
def zeroPrelude (n : Nat) : BStmt :=
  .seq (.seq (.seq (.seq (.basic (.li 16 8)) (.basic (.li 17 0))) (.basic (.li 19 1)))
    (.basic (.li 18 n))) (.basic (.add 20 0 17))

def zeroBody : BStmt :=
  .seq (.seq (.basic (.st .w64 1 20 17)) (.basic (.add 20 20 16))) (.basic (.sub 18 18 19))

def zeroWords (n : Nat) : BStmt := .seq (zeroPrelude n) (.whilenz 18 zeroBody)

/-- A 4 KiB frame: 512 words. -/
def frameZero : BStmt := zeroWords 512

def zeroCost (n : Nat) : Cost Res :=
  bscost (zeroPrelude n) + (nsm n (brC + bscost zeroBody + brC) + brC)

theorem zeroCost_eq (n : Nat) : zeroCost n = mk (5 + 5 * n + 1) 0 n (2 * n + 1) 0 := by
  apply cost_ext <;> simp [zeroCost, nsm_get, bscost, bbcost, brC, mk, zeroPrelude, zeroBody] <;> omega

def ZInv (m0 : Nat → Nat) (p n k : Nat) (st : BSt) : Prop :=
  k ≤ n ∧ st.regs 16 = 8 ∧ st.regs 17 = 0 ∧ st.regs 19 = 1 ∧ st.regs 18 = k ∧
    st.regs 20 = p + 8 * (n - k) ∧
    ∀ x, st.mem x = if p ≤ x ∧ x < p + 8 * (n - k) then 0 else m0 x

theorem zeroBody_step (m0 : Nat → Nat) (p n k : Nat) (hp : p % 8 = 0) (st : BSt)
    (h : ZInv m0 p n (k + 1) st) :
    st.regs 18 ≠ 0 ∧ BOk zeroBody st ∧ ZInv m0 p n k (bsrun zeroBody st) := by
  obtain ⟨hk, h16, h17, h19, h18, h20, hm⟩ := h
  refine ⟨by omega, ?_, ?_⟩
  · simp only [BOk, zeroBody, bsrun, bexec, BBasic.ok, Aligned, Width.bytes, upd]
    simp [h20]; omega
  have hmem : (bsrun zeroBody st).mem = wrLE 8 st.mem (p + 8 * (n - (k + 1))) 0 := by
    simp [bsrun, zeroBody, bexec, upd, h17, h20, Width.bytes]
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [bsrun, zeroBody, bexec, upd, h16]
  · simp [bsrun, zeroBody, bexec, upd, h17]
  · simp [bsrun, zeroBody, bexec, upd, h19]
  · simp [bsrun, zeroBody, bexec, upd, h18, h19]
  · simp [bsrun, zeroBody, bexec, upd, h16, h20]; omega
  intro x
  rw [hmem, wrLE_zero, hm]
  by_cases h1 : p + 8 * (n - (k + 1)) ≤ x ∧ x < p + 8 * (n - (k + 1)) + 8
  · rw [if_pos h1, if_pos (by omega)]
  · rw [if_neg h1]
    by_cases h2 : p ≤ x ∧ x < p + 8 * (n - (k + 1))
    · rw [if_pos h2, if_pos (by omega)]
    · rw [if_neg h2, if_neg (by omega)]

/-- Zeroing `n` words from an 8-aligned base, exact for every `n` and state. -/
theorem zeroWords_spec (n : Nat) (st : BSt) (hp : st.regs 0 % 8 = 0) :
    ∃ st', BEval (zeroWords n) st st' (zeroCost n) ∧
      ∀ x, st'.mem x = if st.regs 0 ≤ x ∧ x < st.regs 0 + 8 * n then 0 else st.mem x := by
  generalize hd : st.regs 0 = p at hp ⊢
  have he := bstraight_eval (zeroPrelude n) st (by simp [BOk, zeroPrelude, BBasic.ok])
  have h0 : ZInv st.mem p n n (bsrun (zeroPrelude n) st) := by
    simp only [ZInv, bsrun, zeroPrelude, bexec, upd]
    refine ⟨Nat.le_refl _, by simp, by simp, by simp, by simp, by simp [hd], ?_⟩
    intro x; simp; intro _ _; omega
  obtain ⟨st', hev, hinv⟩ := bwhile_exact (r := 18) (body := zeroBody) (c := bscost zeroBody)
    (ZInv st.mem p n)
    (fun st h => h.2.2.2.2.1)
    (fun k st1 h => by
      obtain ⟨hnz, hok, hi⟩ := zeroBody_step st.mem p n k hp st1 h
      exact ⟨hnz, _, bstraight_eval zeroBody st1 hok, hi⟩) n _ h0
  exact ⟨st', BEval.seq he hev, fun x => by have := hinv.2.2.2.2.2.2 x; simpa using this⟩

/-- **`frameZero`.** For every state whose base `r0` is 8-aligned: the 4096 bytes
`[r0, r0 + 4096)` become zero, every other byte is unchanged, and the cost is
exactly 2566 instructions, 0 loads, 512 stores, 1025 branches, 0 flushes. -/
theorem frameZero_spec (st : BSt) (hp : st.regs 0 % 8 = 0) :
    ∃ st', BEval frameZero st st' (mk 2566 0 512 1025 0) ∧
      ∀ x, st'.mem x = if st.regs 0 ≤ x ∧ x < st.regs 0 + 4096 then 0 else st.mem x := by
  obtain ⟨st', he, hm⟩ := zeroWords_spec 512 st hp
  exact ⟨st', zeroCost_eq 512 ▸ he, hm⟩

/-- The cost is the only one: any run of `frameZero` costs exactly this. -/
theorem frameZero_cost_unique (st st' : BSt) (c : Cost Res) (hp : st.regs 0 % 8 = 0)
    (h : BEval frameZero st st' c) : c = mk 2566 0 512 1025 0 := by
  obtain ⟨_, he, _⟩ := frameZero_spec st hp
  exact (BEval.det h he).2

/-- Every byte store is one store: 4096 bytes need at least 4096 / 8 = 512
64-bit stores, and `frameZero` uses exactly 512. -/
example : (mk 2566 0 512 1025 0 : Cost Res).get .store * 8 = 4096 := rfl

/-! ## Guarded word runs

`GEval g` is `Eval` restricted to runs in which every executed basic instruction
satisfies the run-time guard `g` (and no inline machine code other than the
empty block). It is how run-time side conditions (64-bit stores here, x86
addressability in `Backend.X64Sys`) are stated for a whole run. -/

inductive GEval (g : Basic → MSt → Prop) : Stmt → MSt → MSt → Cost Res → Prop where
  | basic {b st} : g b st → GEval g (.basic b) st (execB b st) (bcost b)
  | seq {s t st st1 st2 c1 c2} : GEval g s st st1 c1 → GEval g t st1 st2 c2 →
      GEval g (.seq s t) st st2 (c1 + c2)
  | ifz_z {r s t st st' c} : st.regs r = 0 → GEval g s st st' c → GEval g (.ifz r s t) st st' (brC + c)
  | ifz_nz {r s t st st' c} : st.regs r ≠ 0 → GEval g t st st' c →
      GEval g (.ifz r s t) st st' (brC + c + brC)
  | w_z {r s st} : st.regs r = 0 → GEval g (.whilenz r s) st st brC
  | w_nz {r s st st1 st2 c1 c2} : st.regs r ≠ 0 → GEval g s st st1 c1 →
      GEval g (.whilenz r s) st1 st2 c2 → GEval g (.whilenz r s) st st2 (brC + c1 + brC + c2)
  | skip {st} : GEval g (.asm []) st st 0

namespace GEval
variable {g g' : Basic → MSt → Prop}

/-- A guarded run is a run. -/
theorem eval {s st st' c} (h : GEval g s st st' c) : Eval s st st' c := by
  induction h with
  | basic => exact .basic
  | seq _ _ a b => exact .seq a b
  | ifz_z hr _ a => exact .ifz_z hr a
  | ifz_nz hr _ a => exact .ifz_nz hr a
  | w_z hr => exact .w_z hr
  | w_nz hr _ _ a b => exact .w_nz hr a b
  | skip => exact .asm .refl

theorem mono (hg : ∀ b st, g b st → g' b st) {s st st' c} (h : GEval g s st st' c) :
    GEval g' s st st' c := by
  induction h with
  | basic h => exact .basic (hg _ _ h)
  | seq _ _ a b => exact .seq a b
  | ifz_z hr _ a => exact .ifz_z hr a
  | ifz_nz hr _ a => exact .ifz_nz hr a
  | w_z hr => exact .w_z hr
  | w_nz hr _ _ a b => exact .w_nz hr a b
  | skip => exact .skip

/-- Guards combine: two guarded runs of the same program are one run with both guards. -/
theorem and {s st st1 st2 c1 c2} (h1 : GEval g s st st1 c1) (h2 : GEval g' s st st2 c2) :
    GEval (fun b st => g b st ∧ g' b st) s st st1 c1 := by
  induction h1 generalizing st2 c2 with
  | basic h => cases h2 with | basic h' => exact .basic ⟨h, h'⟩
  | seq _ _ ih1 ih2 =>
    cases h2 with
    | seq e1 e2 =>
      obtain ⟨rfl, -⟩ := Eval.det e1.eval (ih1 e1).eval
      exact .seq (ih1 e1) (ih2 e2)
  | ifz_z hr _ ih =>
    cases h2 with
    | ifz_z _ e => exact .ifz_z hr (ih e)
    | ifz_nz h _ => exact absurd hr h
  | ifz_nz hr _ ih =>
    cases h2 with
    | ifz_z h _ => exact absurd h hr
    | ifz_nz _ e => exact .ifz_nz hr (ih e)
  | w_z hr => exact .w_z hr
  | w_nz hr _ _ ih1 ih2 =>
    cases h2 with
    | w_z h => exact absurd h hr
    | w_nz _ e1 e2 =>
      obtain ⟨rfl, -⟩ := Eval.det e1.eval (ih1 e1).eval
      exact .w_nz hr (ih1 e1) (ih2 e2)
  | skip => exact .skip

end GEval

/-- Guards hold along a straight-line run. -/
def GOk (g : Basic → MSt → Prop) : Stmt → MSt → Prop
  | .basic b, st => g b st
  | .seq s t, st => GOk g s st ∧ GOk g t (srun s st)
  | .asm [], _ => True
  | _, _ => False

theorem gstraight {g : Basic → MSt → Prop} :
    ∀ (s : Stmt) (st : MSt), GOk g s st → GEval g s st (srun s st) (scost s)
  | .basic _, _, h => .basic h
  | .seq s t, st, h => .seq (gstraight s st h.1) (gstraight t _ h.2)
  | .asm [], _, _ => .skip
  | .asm (_ :: _), _, h => h.elim
  | .ifz .., _, h => h.elim
  | .whilenz .., _, h => h.elim

/-- `while_exact` for guarded runs. -/
theorem gwhile_exact {g : Basic → MSt → Prop} {r : Nat} {body : Stmt} {c : Cost Res}
    (I : Nat → MSt → Prop) (h0 : ∀ st, I 0 st → st.regs r = 0)
    (hs : ∀ k st, I (k + 1) st → st.regs r ≠ 0 ∧ ∃ st', GEval g body st st' c ∧ I k st') :
    ∀ n st, I n st →
      ∃ st', GEval g (.whilenz r body) st st' (nsm n (brC + c + brC) + brC) ∧ I 0 st' := by
  intro n
  induction n with
  | zero => intro st h; exact ⟨st, by rw [nsm, Cost.zero_add]; exact .w_z (h0 st h), h⟩
  | succ n ih =>
    intro st h
    obtain ⟨hnz, st1, hb, h1⟩ := hs n st h
    obtain ⟨st2, hw, h2⟩ := ih st1 h1
    refine ⟨st2, ?_, h2⟩
    have := GEval.w_nz hnz hb hw
    simpa [nsm, Cost.add_assoc] using this

/-! ## Generic lowering simulation

`BRel st b`: the byte state `b` represents the word state `st`: same registers,
well-formed bytes, and word `a` of `st` is the little-endian quadword at bytes
`[8a, 8a+8)`. This forces every word of `st` below `2^64`.

`Fit64`: every executed store writes a value below `2^64`. Without it the
statement is false (a word store of `2^64` reads back as `2^64`, the 8-byte
store as `0`), so it is a precondition, stated as the guard of a `GEval` run. -/

def Fit64 : Basic → MSt → Prop
  | .st _ rs, st => st.regs rs < 2 ^ 64
  | .ldw k _ ra, st => st.regs ra % k.bytes = 0
  | .stw k ra _, st => st.regs ra % k.bytes = 0
  | _, _ => True

theorem Fit64.sub {b : Basic} {st : MSt} (h : Fit64 b st) : SubAligned b st.regs := by
  cases b <;> simp_all [Fit64, SubAligned]

def BRel (st : MSt) (b : BSt) : Prop :=
  b.regs = st.regs ∧ WF b.mem ∧ ∀ a, wordView b.mem a = st.mem a

theorem sim_basic {bb : Basic} {st : MSt} {b : BSt} (hr : BRel st b) (hf : Fit64 bb st) :
    BRel (execB bb st) (bexec (lowerB bb) b) := by
  obtain ⟨hreg, hwf, hm⟩ := hr
  refine ⟨?_, bexec_wf _ _ hwf, ?_⟩
  · cases bb with
    | ldw k rd ra =>
      simp only [Fit64] at hf
      simp only [lowerB, bexec, execB, hreg, SW.width_bytes, Nat.one_mul]
      rw [rdLE_sub k _ _ hf, ← wordView, hm]
    | _ => simp [lowerB, bexec, execB, hreg, Width.bytes, ← hm, wordView]
  · intro a
    cases bb with
    | stw k ra rs =>
      simp only [Fit64] at hf
      simp only [lowerB, bexec, execB, SW.width_bytes, Nat.one_mul, wordView, upd, hreg]
      rw [rdLE_wrLE_sub k _ _ _ _ hf]
      split
      · next e => rw [e, ← wordView, hm]
      · exact hm a
    | st ra rs =>
      simp only [lowerB, bexec, execB, Width.bytes, wordView, upd]
      simp only [Fit64] at hf
      by_cases e : a = st.regs ra
      · subst e; rw [hreg, if_pos rfl, rdLE_wrLE, Nat.mod_eq_of_lt (by simpa using hf)]
      · rw [if_neg e, ← hm a, wordView]
        apply rdLE_congr; intro x h1 h2; rw [wrLE_at, if_neg]; rw [hreg]; omega
    | _ => simpa [lowerB, bexec, execB] using hm a

theorem bind2_some {α β : Type} {x y : Option α} {f : α → α → β} {p : β}
    (h : (do return f (← x) (← y)) = some p) : ∃ p1 p2, x = some p1 ∧ y = some p2 ∧ p = f p1 p2 := by
  cases x <;> cases y <;> simp at h; exact ⟨_, _, rfl, rfl, h.symm⟩

theorem bind1_some {α β : Type} {x : Option α} {f : α → β} {p : β}
    (h : (do return f (← x)) = some p) : ∃ p1, x = some p1 ∧ p = f p1 := by
  cases x <;> simp at h; exact ⟨_, rfl, h.symm⟩

theorem lower_seq {s t : Stmt} {p : BStmt} (h : lower (.seq s t) = some p) :
    (t = .asm [] ∧ lower s = some p) ∨
      ∃ p1 p2, lower s = some p1 ∧ lower t = some p2 ∧ p = .seq p1 p2 := by
  rcases t with _ | _ | _ | _ | ⟨_ | _⟩
  · exact .inr (bind2_some h)
  · exact .inr (bind2_some h)
  · exact .inr (bind2_some h)
  · exact .inr (bind2_some h)
  · exact .inl ⟨rfl, h⟩
  · exact .inr (bind2_some h)

theorem lower_ifz {r : Nat} {s t : Stmt} {p : BStmt} (h : lower (.ifz r s t) = some p) :
    ∃ p1 p2, lower s = some p1 ∧ lower t = some p2 ∧ p = .ifz r p1 p2 := bind2_some h

theorem lower_while {r : Nat} {s : Stmt} {p : BStmt} (h : lower (.whilenz r s) = some p) :
    ∃ p1, lower s = some p1 ∧ p = .whilenz r p1 := by
  change (do return .whilenz r (← lower s)) = some p at h
  cases e : lower s <;> rw [e] at h <;> simp at h; exact ⟨_, rfl, h.symm⟩

/-- **Generic lowering simulation (G10).** For every word program `s` that lowers
(no inline `asm`) and every run of `s` whose stores are 64-bit, the lowered
byte program, started from any byte state representing the start state, runs
to a byte state representing the final state, with **exactly the same cost**.
Lowered accesses are aligned, so the byte run never gets stuck. -/
theorem lower_sim {s : Stmt} {st st' : MSt} {c : Cost Res} (h : GEval Fit64 s st st' c) :
    ∀ {p : BStmt} {b : BSt}, lower s = some p → BRel st b →
      ∃ b', BEval p b b' c ∧ BRel st' b' := by
  induction h with
  | @basic bb st hf =>
    intro p b hl hr
    simp only [lower, Option.some.injEq] at hl; subst hl
    exact ⟨_, lowerB_cost bb ▸ .basic (lowerB_ok bb b (hr.1 ▸ hf.sub)), sim_basic hr hf⟩
  | @seq s t st st1 st2 c1 c2 h1 h2 ih1 ih2 =>
    intro p b hl hr
    rcases lower_seq hl with ⟨rfl, hl⟩ | ⟨p1, p2, hl1, hl2, rfl⟩
    · cases h2
      obtain ⟨b1, e1, r1⟩ := ih1 hl hr
      exact ⟨b1, by rw [Cost.add_zero]; exact e1, r1⟩
    · obtain ⟨b1, e1, r1⟩ := ih1 hl1 hr
      obtain ⟨b2, e2, r2⟩ := ih2 hl2 r1
      exact ⟨b2, .seq e1 e2, r2⟩
  | ifz_z hz _ ih =>
    intro p b hl hr
    obtain ⟨p1, p2, hl1, -, rfl⟩ := lower_ifz hl
    obtain ⟨b1, e1, r1⟩ := ih hl1 hr
    exact ⟨b1, .ifz_z (by rw [hr.1]; exact hz) e1, r1⟩
  | ifz_nz hz _ ih =>
    intro p b hl hr
    obtain ⟨p1, p2, -, hl2, rfl⟩ := lower_ifz hl
    obtain ⟨b1, e1, r1⟩ := ih hl2 hr
    exact ⟨b1, .ifz_nz (by rw [hr.1]; exact hz) e1, r1⟩
  | w_z hz =>
    intro p b hl hr
    obtain ⟨p1, -, rfl⟩ := lower_while hl
    exact ⟨b, .w_z (by rw [hr.1]; exact hz), hr⟩
  | w_nz hz _ _ ih1 ih2 =>
    intro p b hl hr
    obtain ⟨p1, hl1, rfl⟩ := lower_while hl
    obtain ⟨b1, e1, r1⟩ := ih1 hl1 hr
    obtain ⟨b2, e2, r2⟩ := ih2 hl r1
    exact ⟨b2, .w_nz (by rw [hr.1]; exact hz) e1 e2, r2⟩
  | skip => intro p b hl; simp [lower] at hl

/-- The byte run is the only one: any run of the lowered program ends in a state
representing the word result, at the word cost. -/
theorem lower_sim_unique {s : Stmt} {st st' : MSt} {c : Cost Res} (h : GEval Fit64 s st st' c)
    {p : BStmt} {b b' : BSt} {c' : Cost Res} (hl : lower s = some p) (hr : BRel st b)
    (he : BEval p b b' c') : BRel st' b' ∧ c' = c := by
  obtain ⟨b'', e, r⟩ := lower_sim h hl hr
  obtain ⟨rfl, rfl⟩ := BEval.det he e
  exact ⟨r, rfl⟩

/-- Each byte of a well-formed memory is a digit of the word that covers it. -/
theorem rdLE_digit (k : Nat) (m : Nat → Nat) (hwf : WF m) :
    ∀ (a i : Nat), i < k → rdLE k m a / 256 ^ i % 256 = m (a + i) := by
  induction k with
  | zero => intro _ _ h; omega
  | succ k ih =>
    intro a i hi
    simp only [rdLE]
    have hb := hwf a
    cases i with
    | zero => simp; omega
    | succ i =>
      rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul,
        show (m a % 256 + 256 * rdLE k m (a + 1)) / 256 = rdLE k m (a + 1) by omega,
        ih (a + 1) i (by omega)]
      congr 1; omega

/-- A well-formed byte memory is determined by its word view. -/
theorem byte_of_wordView (m : Nat → Nat) (hwf : WF m) (x : Nat) :
    m x = wordView m (x / 8) / 256 ^ (x % 8) % 256 := by
  rw [wordView, rdLE_digit 8 m hwf _ _ (Nat.mod_lt _ (by decide))]; congr 1; omega

/-- The word state a byte state represents. -/
def wordOf (b : BSt) : MSt := ⟨b.regs, wordView b.mem⟩

theorem brel_wordOf (b : BSt) (hwf : WF b.mem) : BRel (wordOf b) b := ⟨rfl, hwf, fun _ => rfl⟩

/-! ## Compiling byte programs to the ISA

The ISA memory is word-addressed, with sub-word `ldw`/`stw` on byte addresses.
`raise` reads a byte program back as an ISA program when every access is a
64-bit access with scale 8 (an 8-byte stride, ISA `ld`/`st`) or an 8/16/32-bit
access with scale 1 (ISA `ldw`/`stw`), which is exactly the image of `lower`;
other width/scale pairs have no ISA form and are rejected. `bcompile p` compiles `raise p` with the verified `compile`. -/

def raiseB : BBasic → Option Basic
  | .li rd n => some (.li rd n)
  | .add rd a b => some (.add rd a b)
  | .sub rd a b => some (.sub rd a b)
  | .ld .w64 8 rd ra => some (.ld rd ra)
  | .st .w64 8 ra rs => some (.st ra rs)
  | .fence => some .fence
  | .ld .w8 1 rd ra => some (.ldw .b1 rd ra)
  | .ld .w16 1 rd ra => some (.ldw .b2 rd ra)
  | .ld .w32 1 rd ra => some (.ldw .b4 rd ra)
  | .st .w8 1 ra rs => some (.stw .b1 ra rs)
  | .st .w16 1 ra rs => some (.stw .b2 ra rs)
  | .st .w32 1 ra rs => some (.stw .b4 ra rs)
  | _ => none

def raise : BStmt → Option Stmt
  | .basic b => (raiseB b).map .basic
  | .seq s t => do return .seq (← raise s) (← raise t)
  | .ifz r s t => do return .ifz r (← raise s) (← raise t)
  | .whilenz r s => do return .whilenz r (← raise s)

def bcompile (p : BStmt) : Option (List Instr) := (raise p).map compile

theorem raiseB_lowerB (b : Basic) : raiseB (lowerB b) = some b := by
  cases b <;> (try rename_i k _ _; cases k) <;> rfl

theorem lowerB_raiseB {bb : BBasic} {b : Basic} (h : raiseB bb = some b) : lowerB b = bb := by
  unfold raiseB at h; split at h <;> first | (cases h; rfl) | cases h

theorem raise_not_asm {p : BStmt} {s : Stmt} (h : raise p = some s) : ∀ D, s ≠ .asm D := by
  intro D e; subst e
  cases p <;> simp [raise, Option.bind_eq_some_iff] at h

theorem lower_seq_eq {s t : Stmt} (hn : ∀ D, t ≠ .asm D) :
    lower (.seq s t) = (do return .seq (← lower s) (← lower t)) := by
  rcases t with _ | _ | _ | _ | D
  · rfl
  · rfl
  · rfl
  · rfl
  · exact absurd rfl (hn D)

/-- `raise` is a right inverse of `lower`: a raised program lowers back to itself. -/
theorem lower_raise : ∀ {p : BStmt} {s : Stmt}, raise p = some s → lower s = some p
  | .basic bb, s, h => by
    simp only [raise, Option.map_eq_some_iff] at h
    obtain ⟨b, hb, rfl⟩ := h
    simp [lower, lowerB_raiseB hb]
  | .seq p q, s, h => by
    obtain ⟨s1, s2, h1, h2, rfl⟩ := bind2_some h
    have e1 := lower_raise h1
    have e2 := lower_raise h2
    rw [lower_seq_eq (raise_not_asm h2), e1, e2]; rfl
  | .ifz r p q, s, h => by
    obtain ⟨s1, s2, h1, h2, rfl⟩ := bind2_some h
    simp [lower, lower_raise h1, lower_raise h2]
  | .whilenz r p, s, h => by
    obtain ⟨s1, h1, rfl⟩ := bind1_some h
    simp [lower, lower_raise h1]

/-- **`bcompile` correctness.** If a byte program compiles (`raise p = some s`),
then for every 64-bit-store run of `s` and every byte state representing its
start: the byte program runs to a byte state representing the result, and the
compiled ISA image runs from 0 to its end with the same result; both at the
same exact cost. -/
theorem bcompile_correct {p : BStmt} {s : Stmt} (hp : raise p = some s) {st st' : MSt}
    {c : Cost Res} (h : GEval Fit64 s st st' c) {b : BSt} (hb : BRel st b) :
    bcompile p = some (compile s) ∧ (∃ b', BEval p b b' c ∧ BRel st' b') ∧
      Steps (compile s) 0 st (compile s).length st' c :=
  ⟨by simp [bcompile, hp], lower_sim h (lower_raise hp) hb, compile_run h.eval⟩

theorem raise_bulkCopy8 : raise bulkCopy8 = some (gen Examples.bulkCopy) := by
  rw [Examples.bulkCopy_code]; rfl

theorem bcompile_bulkCopy8 : bcompile bulkCopy8 = some (compile (gen Examples.bulkCopy)) := by
  simp [bcompile, raise_bulkCopy8]

/-! ## `frameZero8`: the frame zero as a lowered word program

`frameZero` above addresses bytes (scale 1), which the word ISA cannot express.
`frameZero8` is the lowering of the word program `frameZeroW` (word base `r0`,
512 quadword stores), so it compiles. From word base `q` it writes exactly what
`frameZero` writes from byte base `8q`, at the same exact cost
(`frameZero8_eq_frameZero`). -/

def zeroWPrelude (n : Nat) : Stmt :=
  .seq (.seq (.seq (.seq (.basic (.li 16 1)) (.basic (.li 17 0))) (.basic (.li 19 1)))
    (.basic (.li 18 n))) (.basic (.add 20 0 17))

def zeroWBody : Stmt :=
  .seq (.seq (.basic (.st 20 17)) (.basic (.add 20 20 16))) (.basic (.sub 18 18 19))

/-- Zero `n` words from word base `r0`. -/
def zeroW (n : Nat) : Stmt := .seq (zeroWPrelude n) (.whilenz 18 zeroWBody)

def frameZeroW : Stmt := zeroW 512

def frameZero8 : BStmt :=
  .seq (.seq (.seq (.seq (.seq (.basic (.li 16 1)) (.basic (.li 17 0))) (.basic (.li 19 1)))
    (.basic (.li 18 512))) (.basic (.add 20 0 17)))
    (.whilenz 18 (.seq (.seq (.basic (.st .w64 8 20 17)) (.basic (.add 20 20 16)))
      (.basic (.sub 18 18 19))))

theorem lower_frameZeroW : lower frameZeroW = some frameZero8 := rfl
theorem raise_frameZero8 : raise frameZero8 = some frameZeroW := rfl
theorem bcompile_frameZero8 : bcompile frameZero8 = some (compile frameZeroW) := rfl

def zeroWCost (n : Nat) : Cost Res :=
  scost (zeroWPrelude n) + (nsm n (brC + scost zeroWBody + brC) + brC)

theorem zeroWCost_eq (n : Nat) : zeroWCost n = mk (5 + 5 * n + 1) 0 n (2 * n + 1) 0 := by
  apply cost_ext <;> simp [zeroWCost, nsm_get, scost, bcost, brC, mk, zeroWPrelude, zeroWBody] <;>
    omega

/-- What a run of `zeroW n` from word base `p` needs from a guard: the store and
the pointer increment happen at `r20 ∈ [p, p + n)`, the base copy reads `r0 = p`. -/
def ZNeeds (p n : Nat) (b : Basic) (st : MSt) : Prop :=
  (b = .st 20 17 → st.regs 17 = 0 ∧ p ≤ st.regs 20 ∧ st.regs 20 < p + n) ∧
  (b = .add 20 20 16 → st.regs 16 = 1 ∧ p ≤ st.regs 20 ∧ st.regs 20 < p + n) ∧
  (b = .add 20 0 17 → st.regs 17 = 0 ∧ st.regs 0 = p)

/-- The basic instructions of `zeroW n`. -/
def zeroWBasics (n : Nat) : List Basic :=
  [.li 16 1, .li 17 0, .li 19 1, .li 18 n, .add 20 0 17, .st 20 17, .add 20 20 16, .sub 18 18 19]

def ZInvW (m0 : Nat → Nat) (p n k : Nat) (st : MSt) : Prop :=
  k ≤ n ∧ st.regs 16 = 1 ∧ st.regs 17 = 0 ∧ st.regs 19 = 1 ∧ st.regs 18 = k ∧
    st.regs 20 = p + (n - k) ∧
    ∀ a, st.mem a = if p ≤ a ∧ a < p + (n - k) then 0 else m0 a

/-- **Word frame zero, for every guard the run satisfies.** From word base
`p = r0`, `zeroW n` zeroes words `[p, p + n)`, keeps every other word, at exactly
`zeroWCost n`, as a run guarded by any `g` that holds wherever `ZNeeds` does. -/
theorem zeroW_spec (g : Basic → MSt → Prop) (n : Nat) (st : MSt)
    (hg : ∀ b s, b ∈ zeroWBasics n → ZNeeds (st.regs 0) n b s → g b s) :
    ∃ st', GEval g (zeroW n) st st' (zeroWCost n) ∧
      ∀ a, st'.mem a = if st.regs 0 ≤ a ∧ a < st.regs 0 + n then 0 else st.mem a := by
  generalize hd : st.regs 0 = p at hg ⊢
  have he := gstraight (g := g) (zeroWPrelude n) st (by
    simp only [GOk, zeroWPrelude, srun]
    refine ⟨⟨⟨⟨hg _ _ (by simp [zeroWBasics]) ?_, hg _ _ (by simp [zeroWBasics]) ?_⟩, hg _ _ (by simp [zeroWBasics]) ?_⟩, hg _ _ (by simp [zeroWBasics]) ?_⟩, hg _ _ (by simp [zeroWBasics]) ?_⟩ <;>
      simp [ZNeeds, execB, upd, hd])
  have h0 : ZInvW st.mem p n n (srun (zeroWPrelude n) st) := by
    simp only [ZInvW, srun, zeroWPrelude, execB, upd]
    refine ⟨Nat.le_refl _, by simp, by simp, by simp, by simp, by simp [hd], ?_⟩
    intro a; simp; intro _ _; omega
  obtain ⟨st', hev, hinv⟩ := gwhile_exact (g := g) (r := 18) (body := zeroWBody)
    (c := scost zeroWBody) (ZInvW st.mem p n)
    (fun st h => h.2.2.2.2.1)
    (fun k st1 h => by
      obtain ⟨hk, h16, h17, h19, h18, h20, hm⟩ := h
      refine ⟨by omega, _, gstraight _ _ ?_, ?_⟩
      · simp only [GOk, zeroWBody, srun]
        refine ⟨⟨hg _ _ (by simp [zeroWBasics]) ?_, hg _ _ (by simp [zeroWBasics]) ?_⟩, hg _ _ (by simp [zeroWBasics]) ?_⟩ <;>
          simp [ZNeeds, execB, upd, h16, h17, h20] <;> omega
      · refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [srun, zeroWBody, execB, upd, h16]
        · simp [srun, zeroWBody, execB, upd, h17]
        · simp [srun, zeroWBody, execB, upd, h19]
        · simp [srun, zeroWBody, execB, upd, h18, h19]
        · simp [srun, zeroWBody, execB, upd, h16, h20]; omega
        · intro a
          simp only [srun, zeroWBody, execB, upd, h17, h20, hm]
          by_cases h1 : a = p + (n - (k + 1))
          · simp [h1]; omega
          · simp only [h1, if_false]
            by_cases h2 : p ≤ a ∧ a < p + (n - (k + 1))
            · rw [if_pos h2, if_pos (by omega)]
            · rw [if_neg h2, if_neg (by omega)]) n _ h0
  exact ⟨st', GEval.seq he hev, fun a => by have := hinv.2.2.2.2.2.2 a; simpa using this⟩

/-- **`frameZero8`, through the generic lowering simulation.** For every
well-formed byte state with word base `q = r0`: the 4096 bytes `[8q, 8q + 4096)`
become zero, every other byte is unchanged, and the cost is exactly 2566
instructions, 0 loads, 512 stores, 1025 branches, 0 flushes. No alignment
precondition: the base is a word index. -/
theorem frameZero8_spec (b : BSt) (hwf : WF b.mem) :
    ∃ b', BEval frameZero8 b b' (mk 2566 0 512 1025 0) ∧
      ∀ x, b'.mem x = if 8 * b.regs 0 ≤ x ∧ x < 8 * b.regs 0 + 4096 then 0 else b.mem x := by
  obtain ⟨st', he, hm⟩ := zeroW_spec Fit64 512 (wordOf b) (fun bb s hb hz => by
    simp only [zeroWBasics, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> try trivial
    show s.regs 17 < 2 ^ 64
    rw [(hz.1 rfl).1]; decide)
  obtain ⟨b', e, ⟨-, hwf', hv⟩⟩ := lower_sim he lower_frameZeroW (brel_wordOf b hwf)
  refine ⟨b', zeroWCost_eq 512 ▸ e, fun x => ?_⟩
  have hm' : ∀ a, st'.mem a = if b.regs 0 ≤ a ∧ a < b.regs 0 + 512 then 0 else wordView b.mem a := hm
  rw [byte_of_wordView _ hwf' x, hv, hm']
  split <;> split
  · simp
  · omega
  · omega
  · exact (byte_of_wordView _ hwf x).symm

/-- `frameZero8` from word base `q` and `frameZero` from byte base `8q` write the
same memory at the same exact cost. -/
theorem frameZero8_eq_frameZero (b b8 : BSt) (hwf : WF b.mem) (hm : b8.mem = b.mem)
    (hq : b.regs 0 = 8 * b8.regs 0) :
    ∃ b1 b2, BEval frameZero b b1 (mk 2566 0 512 1025 0) ∧
      BEval frameZero8 b8 b2 (mk 2566 0 512 1025 0) ∧ b1.mem = b2.mem := by
  obtain ⟨b1, e1, m1⟩ := frameZero_spec b (by omega)
  obtain ⟨b2, e2, m2⟩ := frameZero8_spec b8 (hm ▸ hwf)
  exact ⟨b1, b2, e1, e2, funext fun x => by rw [m1, m2, hm, hq]⟩

end FormLang.Sys.ByteMem
