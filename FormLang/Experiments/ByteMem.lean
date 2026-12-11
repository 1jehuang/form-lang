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

/-! ## Lowering word programs to 8-byte strides -/

/-- Word `ld`/`st` become 64-bit accesses with scale 8; the rest is unchanged. -/
def lowerB : Basic → BBasic
  | .li rd n => .li rd n
  | .add rd a b => .add rd a b
  | .sub rd a b => .sub rd a b
  | .ld rd ra => .ld .w64 8 rd ra
  | .st ra rs => .st .w64 8 ra rs
  | .fence => .fence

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

/-- Lowered accesses are always aligned: word programs never fault after lowering. -/
theorem lowerB_ok (b : Basic) (st : BSt) : (lowerB b).ok st := by
  cases b <;> simp [lowerB, BBasic.ok, Aligned, Width.bytes, Nat.mul_mod_right]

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

end FormLang.Sys.ByteMem
