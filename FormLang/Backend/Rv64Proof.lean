import FormLang.Backend.Rv64

/-!
# Correctness of the RV64 lowering

An abstract semantics for the RV64 subset `RInstr` the backend emits, and a proof that
`lowerA` preserves `Isa` semantics and maps cost exactly:

* `sim`: every safe Isa run from pc `k` to pc `k'` is matched by an RV64 run from
  `start C k` to `start C k'` that retires exactly the sum of `rvLen` over the executed
  Isa instructions, preserving the state relation `Rel`.
* `sim_halt`: a run ending at `C.length` ends on the halting `ecall`.
* `SRun.toSteps`: a safe run is an ordinary `Isa.Steps` run with the same Isa cost.

## Model

* Registers hold naturals, every write is reduced mod `2^64` (`wr`); `x0` reads 0.
  `addiw` / `lui` produce sign-extended 32-bit results (`sext32`).
* Memory is a function from byte addresses to doubleword values (`ld`/`sd` only touch
  addresses `gp + 8 a`, always 8-aligned; translation, the UART mapping and caches
  are not modelled). `sfence` is a no-op.
* Branch / jump offsets are in instructions; `RInstr.encode` multiplies them by 4.
  The bit-level encoders (`rType`, `bType`, ...) are trusted, not proved; the range
  checks that make them faithful (`fits (4*o) 13` for `beq`, `fits (4*o) 21` for `jal`,
  constants `< 2^64`, registers `≤ 26`) are enforced by `lowerI` / `lowerB`.

## Side conditions not checkable at compile time (`Safe`)

Isa values are unbounded naturals, RV64 values are 64-bit. A step is `Safe` when its
`add` does not overflow `2^64` and its `ld`/`st` address is below the window size `N`
(with `gp + 8 N ≤ 2^64`). Truncated `sub` needs no condition (lowered exactly).
-/

namespace FormLang.Backend.Rv64
open Isa

/-- `2^64`, as a literal so `omega` can use it. -/
scoped notation "W" => 18446744073709551616

def wr (z : Int) : Nat := (z % W).toNat

def sext32 (z : Int) : Int :=
  if z % 4294967296 < 2147483648 then z % 4294967296 else z % 4294967296 - 4294967296

structure RSt where
  x : Nat → Nat
  mem : Nat → Nat

def RSt.rd (t : RSt) (r : Nat) : Nat := if r = 0 then 0 else t.x r
def RSt.set (t : RSt) (r v : Nat) : RSt := if r = 0 then t else { t with x := upd t.x r v }

def exec1 : RInstr → RSt → RSt
  | .addi rd rs i, t => t.set rd (wr (t.rd rs + i))
  | .addiw rd rs i, t => t.set rd (wr (sext32 (t.rd rs + i)))
  | .lui rd i, t => t.set rd (wr (sext32 (i * 4096)))
  | .slli rd rs sh, t => t.set rd (wr (t.rd rs * 2 ^ sh))
  | .add rd a b, t => t.set rd (wr (t.rd a + t.rd b))
  | .sub rd a b, t => t.set rd (wr ((t.rd a : Int) - t.rd b))
  | .sltu rd a b, t => t.set rd (if t.rd a < t.rd b then 1 else 0)
  | .and rd a b, t => t.set rd (t.rd a &&& t.rd b)
  | .ld rd rs, t => t.set rd (t.mem (t.rd rs))
  | .sd rs2 rs1, t => { t with mem := upd t.mem (t.rd rs1) (t.rd rs2) }
  | _, t => t

/-- Next pc, `none` = halt (`ecall` traps to the monitor). -/
def next : RInstr → Int → RSt → Option Int
  | .beq a b o, pc, t => some (if t.rd a = t.rd b then pc + o else pc + 1)
  | .j o, pc, _ => some (pc + o)
  | .ecall, _, _ => none
  | _, pc, _ => some (pc + 1)

def fetchR (P : List RInstr) (pc : Int) : Option RInstr :=
  if 0 ≤ pc then P[pc.toNat]? else none

/-- RV64 execution; the `Nat` counts retired instructions (`minstret`). -/
inductive RSteps (P : List RInstr) : Int → RSt → Int → RSt → Nat → Prop where
  | refl {pc t} : RSteps P pc t pc t 0
  | step {pc t i pc' pc'' t'' n} : fetchR P pc = some i → next i pc t = some pc' →
      RSteps P pc' (exec1 i t) pc'' t'' n → RSteps P pc t pc'' t'' (n + 1)

theorem RSteps.trans {P : List RInstr} {a b c : Int} {t1 t2 t3 : RSt} {n m : Nat}
    (h1 : RSteps P a t1 b t2 n) (h2 : RSteps P b t2 c t3 m) : RSteps P a t1 c t3 (n + m) := by
  induction h1 with
  | refl => simpa using h2
  | step hf hn _ ih => rw [Nat.add_right_comm]; exact .step hf hn (ih h2)

/-! ## Straight-line code -/

def isSeq : RInstr → Bool
  | .beq .. | .j _ | .ecall => false
  | _ => true

def execL (L : List RInstr) (t : RSt) : RSt := L.foldl (fun t i => exec1 i t) t

theorem next_seq {i : RInstr} (h : isSeq i = true) (pc : Int) (t : RSt) :
    next i pc t = some (pc + 1) := by
  cases i <;> simp_all [isSeq, next]

theorem fetchR_mid {P pre L post : List RInstr} {i : RInstr} (hP : P = pre ++ i :: post) :
    fetchR P pre.length = some i := by
  subst hP; simp [fetchR]

theorem run_seq (P post : List RInstr) : ∀ (L pre : List RInstr) (t : RSt),
    P = pre ++ L ++ post → (∀ i ∈ L, isSeq i = true) →
    RSteps P pre.length t (pre.length + L.length) (execL L t) L.length
  | [], pre, t, _, _ => by simpa [execL] using RSteps.refl
  | i :: L, pre, t, hP, hs => by
    have h1 : fetchR P pre.length = some i := by
      rw [hP]; simp [fetchR]
    have ih := run_seq P post L (pre ++ [i]) (exec1 i t) (by simp [hP])
      (fun j hj => hs j (by simp [hj]))
    simp only [List.length_append, List.length_singleton] at ih
    have := RSteps.step h1 (next_seq (hs i (by simp)) _ t) ih
    have e : ((pre.length + 1 : Nat) : Int) + (L.length : Int) =
        (pre.length : Int) + ((i :: L).length : Nat) := by simp; omega
    rw [e] at this
    simpa [execL] using this

/-! ## Register / memory access lemmas -/

@[simp] theorem set_mem (t : RSt) (r v : Nat) : (t.set r v).mem = t.mem := by
  unfold RSt.set; split <;> rfl

theorem set_x (t : RSt) (r v q : Nat) (hr : r ≠ 0) :
    (t.set r v).x q = if q = r then v else t.x q := by
  simp [RSt.set, hr, upd]

theorem rd_nz (t : RSt) {r : Nat} (h : r ≠ 0) : t.rd r = t.x r := by simp [RSt.rd, h]

theorem wr_nat {n : Nat} (h : n < W) : wr n = n := by
  unfold wr; omega

/-! ## `li` -/

theorem execL_append (A B : List RInstr) (t : RSt) : execL (A ++ B) t = execL B (execL A t) := by
  simp [execL, List.foldl_append]

theorem set_set (t : RSt) (r a b : Nat) : (t.set r a).set r b = t.set r b := by
  unfold RSt.set; by_cases h : r = 0 <;> simp [h]
  funext q; simp [upd]; split <;> rfl

theorem set_rd_self (t : RSt) {r : Nat} (h : r ≠ 0) (v : Nat) : (t.set r v).rd r = v := by
  simp [RSt.rd, RSt.set, h, upd]

def B : Nat → Int
  | 0 => 2147483648
  | f + 1 => 4096 * B f - 2048

theorem B_pos : ∀ f, 2147483648 ≤ B f
  | 0 => by simp [B]
  | f + 1 => by have := B_pos f; simp only [B]; omega

theorem liS_seq (rd : Nat) : ∀ f v, ∀ i ∈ liS rd f v, isSeq i = true
  | 0, _ => by simp [liS]
  | f + 1, v => by
    have ih := liS_seq rd f
    unfold liS
    split
    · simp [isSeq]
    split
    · intro i hi; simp at hi
      rcases hi with h | ⟨_, h⟩ <;> subst h <;> rfl
    intro i hi
    simp only [List.mem_append, List.mem_cons] at hi
    rcases hi with h | h | h
    · exact ih _ _ h
    · subst h; rfl
    · split at h <;> simp_all [isSeq]

theorem wr_eq (a b : Int) (h : a % W = b % W) : wr a = wr b := by
  unfold wr; rw [h]

theorem wr_cast (z : Int) : ((wr z : Nat) : Int) = z % W := by
  unfold wr; omega

theorem liS_exec (rd : Nat) (hrd : rd ≠ 0) :
    ∀ f fuel v t, f < fuel → -B f ≤ v → v < B f → execL (liS rd fuel v) t = t.set rd (wr v)
  | f, fuel + 1, v, t, hf, hlo, hhi => by
    unfold liS
    split
    · simp [execL, exec1, RSt.rd]
    split
    · rename_i h12 h32
      simp [fits] at h32
      dsimp only
      split
      · simp only [execL, List.foldl_cons, List.foldl_nil, exec1]
        congr 1; apply wr_eq; unfold sext32; split <;> omega
      · simp only [execL, List.foldl_cons, List.foldl_nil, exec1, set_set, set_rd_self _ hrd]
        congr 1; apply wr_eq
        rw [wr_cast]; unfold sext32; split <;> split <;> omega
    · rename_i h12 h32
      simp [fits] at h32
      dsimp only
      cases f with
      | zero => simp [B] at hlo hhi; omega
      | succ f =>
        have hB := B_pos f
        simp only [B] at hlo hhi
        have ih := liS_exec rd hrd f fuel ((v - (((v % 4096) + 2048) % 4096 - 2048)) / 4096)
          t (by omega) (by omega) (by omega)
        rw [execL_append, ih]
        split
        · simp only [execL, List.foldl_cons, List.foldl_nil, exec1, set_set, set_rd_self _ hrd]
          congr 1; apply wr_eq; rw [wr_cast]; omega
        · simp only [execL, List.foldl_cons, List.foldl_nil, exec1, set_set, set_rd_self _ hrd]
          congr 1; apply wr_eq; rw [wr_cast]; push_cast; rw [wr_cast]; omega

theorem li_exec {rd n : Nat} (hrd : rd ≠ 0) (hn : n < W) (t : RSt) :
    execL (liS rd 12 (toS64 n)) t = t.set rd n := by
  have h3 : W ≤ 2 * B 3 := by simp [B]
  rw [liS_exec rd hrd 3 12 _ t (by omega) (by unfold toS64; split <;> omega)
    (by unfold toS64; split <;> omega)]
  congr 1; unfold wr toS64; split <;> omega


/-! ## Shape of lowered instructions -/

theorem reg_ok {r q : Nat} (h : reg r = .ok q) : r ≤ 26 ∧ q = 5 + r := by
  unfold reg at h; split at h <;> simp_all [Except.ok.injEq]

theorem bind_ok {α β ε} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

macro "lowerB_tac" : tactic => `(tactic| (simp_all [lowerB, reg, throw, throwThe,
  MonadExceptOf.throw, bind, Except.bind, Functor.map, Except.map, pure, Except.pure]; try omega))

theorem lowerB_li {rd n : Nat} {L : List RInstr} (h : lowerB (.li rd n) = .ok L) :
    rd ≤ 26 ∧ n < W ∧ L = liS (5 + rd) 12 (toS64 n) := by
  by_cases hn : W ≤ n <;> by_cases hr : rd ≤ 26 <;> lowerB_tac

theorem lowerB_add {rd a b : Nat} {L : List RInstr} (h : lowerB (.add rd a b) = .ok L) :
    rd ≤ 26 ∧ a ≤ 26 ∧ b ≤ 26 ∧ L = [.add (5 + rd) (5 + a) (5 + b)] := by
  by_cases h1 : rd ≤ 26 <;> by_cases h2 : a ≤ 26 <;> by_cases h3 : b ≤ 26 <;> lowerB_tac

theorem lowerB_sub {rd a b : Nat} {L : List RInstr} (h : lowerB (.sub rd a b) = .ok L) :
    rd ≤ 26 ∧ a ≤ 26 ∧ b ≤ 26 ∧
      L = [.sltu TP (5 + a) (5 + b), .sub (5 + rd) (5 + a) (5 + b), .addi TP TP (-1),
        .and (5 + rd) (5 + rd) TP] := by
  by_cases h1 : rd ≤ 26 <;> by_cases h2 : a ≤ 26 <;> by_cases h3 : b ≤ 26 <;> lowerB_tac

theorem lowerB_ld {rd ra : Nat} {L : List RInstr} (h : lowerB (.ld rd ra) = .ok L) :
    rd ≤ 26 ∧ ra ≤ 26 ∧ L = [.slli TP (5 + ra) 3, .add TP TP GP, .ld (5 + rd) TP] := by
  by_cases h1 : rd ≤ 26 <;> by_cases h2 : ra ≤ 26 <;> lowerB_tac

theorem lowerB_st {ra rs : Nat} {L : List RInstr} (h : lowerB (.st ra rs) = .ok L) :
    ra ≤ 26 ∧ rs ≤ 26 ∧ L = [.slli TP (5 + ra) 3, .add TP TP GP, .sd (5 + rs) TP] := by
  by_cases h1 : ra ≤ 26 <;> by_cases h2 : rs ≤ 26 <;> lowerB_tac

/-! ## State relation and per-instruction simulation -/

/-- Isa state `s` is represented by RV64 state `t`: `gp` in `x3`, Isa register `r` in
`x(5+r)`, Isa word `a < N` at byte address `gp + 8 a`, all values 64-bit. -/
structure Rel (gp N : Nat) (s : MSt) (t : RSt) : Prop where
  gpx : t.x 3 = gp
  reg : ∀ r ≤ 26, t.x (5 + r) = s.regs r
  word : ∀ r ≤ 26, s.regs r < W
  mem : ∀ a < N, t.mem (gp + 8 * a) = s.mem a
  mword : ∀ a < N, s.mem a < W
  room : gp + 8 * N ≤ W

/-- Run-time side conditions of one Isa step. -/
def Safe (N : Nat) : Instr → MSt → Prop
  | .basic (.add _ a b), s => s.regs a + s.regs b < W
  | .basic (.ld _ ra), s => s.regs ra < N
  | .basic (.st ra _), s => s.regs ra < N
  | _, _ => True

theorem Rel.set {gp N s t} (h : Rel gp N s t) {rd v : Nat} (hrd : rd ≤ 26) (hv : v < W) :
    Rel gp N { s with regs := upd s.regs rd v } (t.set (5 + rd) v) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, h.room⟩
  · rw [set_x _ _ _ _ (by omega), if_neg (by omega), h.gpx]
  · intro r hr; rw [set_x _ _ _ _ (by omega)]; simp [upd]
    by_cases e : r = rd
    · simp [e]
    · simp [e, h.reg r hr]
  · intro r hr; simp [upd]; split
    · exact hv
    · exact h.word r hr
  · intro a ha; simp [h.mem a ha]
  · exact h.mword

theorem Rel.congr {gp N s t t'} (h : Rel gp N s t) (hx : ∀ q, q ≠ 4 → t'.x q = t.x q)
    (hm : t'.mem = t.mem) : Rel gp N s t' := by
  refine ⟨?_, ?_, h.word, ?_, h.mword, h.room⟩
  · rw [hx 3 (by decide), h.gpx]
  · intro r hr; rw [hx _ (by omega), h.reg r hr]
  · intro a ha; rw [hm, h.mem a ha]

theorem Rel.rd {gp N s t} (h : Rel gp N s t) {r : Nat} (hr : r ≤ 26) : t.rd (5 + r) = s.regs r := by
  rw [rd_nz _ (by omega), h.reg r hr]

theorem rd_set (t : RSt) (r v q : Nat) (hq : q ≠ 0) :
    (t.set r v).rd q = if q = r then v else t.rd q := by
  unfold RSt.rd RSt.set; by_cases h : r = 0 <;> by_cases e : q = r <;> simp_all [upd]

theorem sim_basic {gp N : Nat} {b : Basic} {L : List RInstr} {s : MSt} {t : RSt}
    (hL : lowerB b = .ok L) (hR : Rel gp N s t) (hs : Safe N (.basic b) s) :
    Rel gp N (execB b s) (execL L t) ∧ ∀ i ∈ L, isSeq i = true := by
  cases b with
  | li rd n =>
    obtain ⟨hr, hn, rfl⟩ := lowerB_li hL
    refine ⟨?_, liS_seq _ _ _⟩
    rw [li_exec (by omega) hn]; exact hR.set hr hn
  | add rd a b =>
    obtain ⟨hr, ha, hb, rfl⟩ := lowerB_add hL
    simp only [Safe] at hs
    refine ⟨?_, by simp [isSeq]⟩
    simp only [execL, List.foldl_cons, List.foldl_nil, exec1, hR.rd ha, hR.rd hb, execB]
    have : wr ((s.regs a : Int) + s.regs b) = s.regs a + s.regs b := by
      rw [← wr_nat hs]; rfl
    rw [this]; exact hR.set hr hs
  | sub rd a b =>
    obtain ⟨hr, ha, hb, rfl⟩ := lowerB_sub hL
    refine ⟨?_, by simp [isSeq]⟩
    have wa := hR.word a ha; have wb := hR.word b hb
    have hv : s.regs a - s.regs b < W := by omega
    simp only [execL, List.foldl_cons, List.foldl_nil, exec1, execB, TP]
    refine (hR.set hr hv).congr ?_ (by simp)
    intro q hq
    simp (disch := omega) only [set_x, rd_set, if_pos, if_neg, ite_true, ite_false, hR.rd ha, hR.rd hb]
    split
    · rename_i e; subst e
      by_cases lt : s.regs a < s.regs b
      · simp [lt, wr]; omega
      · simp only [lt, if_false]
        have e1 : wr ((s.regs a : Int) - s.regs b) = s.regs a - s.regs b := by unfold wr; omega
        have e2 : wr ((0 : Nat) + -1 : Int) = 2 ^ 64 - 1 := by decide
        rw [e1, e2, Nat.and_two_pow_sub_one_eq_mod]; omega
    · rfl
  | ld rd ra =>
    obtain ⟨hr, ha, rfl⟩ := lowerB_ld hL
    simp only [Safe] at hs
    refine ⟨?_, by simp [isSeq]⟩
    have room := hR.room
    simp only [execL, List.foldl_cons, List.foldl_nil, exec1, execB, TP, GP]
    refine (hR.set hr (hR.mword _ hs)).congr ?_ (by simp)
    intro q hq
    simp (disch := omega) only [set_x, rd_set, if_pos, if_neg, ite_true, ite_false, hR.rd ha, set_mem]
    split
    · rw [rd_nz _ (by decide), hR.gpx]
      have e : wr (((wr ((s.regs ra : Int) * 2 ^ 3) : Nat) : Int) + (gp : Int)) = gp + 8 * s.regs ra := by
        rw [wr_cast]; unfold wr; omega
      rw [e, hR.mem _ hs]
    · rfl
  | st ra rs =>
    obtain ⟨hr, hs', rfl⟩ := lowerB_st hL
    simp only [Safe] at hs
    refine ⟨?_, by simp [isSeq]⟩
    have room := hR.room
    simp only [execL, List.foldl_cons, List.foldl_nil, exec1, execB, TP, GP]
    simp (disch := omega) only [set_x, rd_set, if_pos, if_neg, ite_true, ite_false, hR.rd hr, hR.rd hs', set_mem]
    rw [rd_nz _ (by decide), hR.gpx]
    have e : wr (((wr ((s.regs ra : Int) * 2 ^ 3) : Nat) : Int) + (gp : Int)) = gp + 8 * s.regs ra := by
      rw [wr_cast]; unfold wr; omega
    rw [e]
    refine ⟨?_, ?_, hR.word, ?_, ?_, hR.room⟩
    · simp (disch := omega) only [set_x, if_neg, hR.gpx]
    · intro r h; simp (disch := omega) only [set_x, if_neg, hR.reg r h]
    · intro a ha; simp only [upd]
      by_cases e : a = s.regs ra
      · subst e; simp
      · rw [if_neg (by omega), if_neg e, hR.mem a ha]
    · intro a ha; simp only [upd]; split
      · exact hR.word rs hs'
      · exact hR.mword a ha
  | fence =>
    simp [lowerB, pure, Except.pure] at hL; subst hL
    exact ⟨by simpa [execL, exec1, execB] using hR, by simp [isSeq]⟩
  | ldw => simp [lowerB, throw, throwThe, MonadExceptOf.throw] at hL
  | stw => simp [lowerB, throw, throwThe, MonadExceptOf.throw] at hL

/-! ## Code layout -/

theorem tgt_ok {C : List Instr} {pc : Nat} {d o : Int} (h : tgt C pc d = .ok o) :
    0 ≤ (pc : Int) + d ∧ (pc : Int) + d ≤ C.length ∧
      o = (start C ((pc : Int) + d).toNat : Int) - start C pc := by
  unfold tgt at h; dsimp only at h; split at h
  · cases h
  · rename_i hc; simp at h; refine ⟨by omega, by omega, h.symm⟩

theorem lowerI_bz {C : List Instr} {pc r : Nat} {d : Int} {b : List RInstr}
    (h : lowerI C pc (.bz r d) = .ok b) :
    r ≤ 26 ∧ ∃ o, tgt C pc d = .ok o ∧ b = [.beq (5 + r) 0 o] := by
  unfold lowerI lowerUsing at h
  cases ht : tgt C pc d with
  | error e => simp [ht, bind, Except.bind] at h
  | ok o =>
    by_cases hf : fits (4 * o) 13 <;> by_cases hr : r ≤ 26 <;>
      simp_all [bind, Except.bind, reg, throw, throwThe, MonadExceptOf.throw, Functor.map,
        Except.map, pure, Except.pure] <;> omega

theorem lowerI_jmp {C : List Instr} {pc : Nat} {d : Int} {b : List RInstr}
    (h : lowerI C pc (.jmp d) = .ok b) : ∃ o, tgt C pc d = .ok o ∧ b = [.j o] := by
  unfold lowerI lowerUsing at h
  cases ht : tgt C pc d with
  | error e => simp [ht, bind, Except.bind] at h
  | ok o =>
    by_cases hf : fits (4 * o) 21 <;>
      simp_all [bind, Except.bind, throw, throwThe, MonadExceptOf.throw, pure, Except.pure]

theorem lowerI_len {C : List Instr} {pc : Nat} {i : Instr} {b : List RInstr}
    (h : lowerI C pc i = .ok b) : b.length = rvLen i := by
  cases i with
  | basic bb => simp only [lowerI,lowerUsing] at h; simp [rvLen, h]
  | bz r d => obtain ⟨_, o, _, rfl⟩ := lowerI_bz h; rfl
  | jmp d => obtain ⟨o, _, rfl⟩ := lowerI_jmp h; rfl

theorem lowerFrom_layout (C : List Instr) : ∀ (L : List Instr) (k : Nat) (P : List RInstr),
    lowerFrom C k L = .ok P →
    (∀ j (hj : j < L.length), ∃ b pre post, lowerI C (k + j) L[j] = .ok b ∧
      P = pre ++ b ++ post ∧ pre.length = ((L.take j).map rvLen).sum) ∧
    (∃ pre, P = pre ++ [.ecall] ∧ pre.length = (L.map rvLen).sum)
  | [], k, P, h => by
    simp [lowerFrom] at h; subst h
    exact ⟨fun j hj => by simp at hj, [], by simp, by simp⟩
  | i :: L, k, P, h => by
    simp only [lowerFrom, bind, Except.bind] at h
    split at h; · cases h
    rename_i b0 hb0
    split at h; · cases h
    rename_i R hR
    simp [pure, Except.pure] at h; subst h
    have hl := lowerI_len hb0
    obtain ⟨ih1, ih2⟩ := lowerFrom_layout C L (k + 1) R hR
    refine ⟨?_, ?_⟩
    · intro j hj
      cases j with
      | zero => exact ⟨b0, [], R, by simpa using hb0, by simp, by simp⟩
      | succ j =>
        obtain ⟨b, pre, post, h1, h2, h3⟩ := ih1 j (by simp at hj; omega)
        refine ⟨b, b0 ++ pre, post, ?_, by simp [h2], ?_⟩
        · simpa [Nat.add_assoc, Nat.add_comm 1 j] using h1
        · simp [h3, hl]
    · obtain ⟨pre, h1, h2⟩ := ih2
      exact ⟨b0 ++ pre, by simp [h1], by simp [h2, hl]⟩

theorem start_succ (C : List Instr) {k : Nat} (hk : k < C.length) :
    start C (k + 1) = start C k + rvLen C[k] := by
  unfold start; rw [List.take_add_one, List.getElem?_eq_getElem hk]
  simp only [Option.toList, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Nat.add_zero]

theorem start_len (C : List Instr) : start C C.length = (C.map rvLen).sum := by
  unfold start; rw [List.take_of_length_le (Nat.le_refl _)]

/-! ## Whole-program simulation -/

/-- A safe Isa run that also counts the RV64 instructions its lowering retires. -/
inductive SRun (C : List Instr) (N : Nat) : Int → MSt → Int → MSt → Cost Res → Nat → Prop where
  | refl {pc s} : SRun C N pc s pc s 0 0
  | step {pc s i pc' s' c pc'' s'' c' n} :
      fetch C pc = some i → stepI i pc s = (pc', s', c) → Safe N i s →
      SRun C N pc' s' pc'' s'' c' n → SRun C N pc s pc'' s'' (c + c') (rvLen i + n)

theorem SRun.toSteps {C N a s b s' c n} (h : SRun C N a s b s' c n) : Steps C a s b s' c := by
  induction h with
  | refl => exact .refl
  | step hf hs _ _ ih => exact .step hf hs ih

theorem RSteps.one {P : List RInstr} {pc pc' : Int} {t : RSt} {i : RInstr}
    (hf : fetchR P pc = some i) (hn : next i pc t = some pc') : RSteps P pc t pc' (exec1 i t) 1 :=
  .step hf hn .refl

/-- **Simulation.** A safe Isa run of `C` from `pc` to `pc'` with Isa cost `c` is matched
by an RV64 run of `lowerA C` from `start C pc` to `start C pc'` retiring exactly `n`
instructions, where `n` sums `rvLen` over the executed Isa instructions. -/
theorem sim {C : List Instr} {P : List RInstr} {gp N : Nat} (hP : lowerA C = .ok P)
    {pc pc' : Int} {s s' : MSt} {c : Cost Res} {n : Nat} (h : SRun C N pc s pc' s' c n) :
    ∀ t, 0 ≤ pc → pc ≤ C.length → Rel gp N s t →
    ∃ t', RSteps P (start C pc.toNat) t (start C pc'.toNat) t' n ∧ Rel gp N s' t' ∧
      0 ≤ pc' ∧ pc' ≤ C.length := by
  have lay := (lowerFrom_layout C C 0 P hP).1
  induction h with
  | refl => intro t h0 h1 hR; exact ⟨t, .refl, hR, h0, h1⟩
  | @step pc s i pc' s' c pc'' s'' c' n hf hst hsafe _ ih =>
    intro t h0 _ hR
    simp only [fetch, h0, if_true] at hf
    have hk : pc.toNat < C.length := by
      rcases Nat.lt_or_ge pc.toNat C.length with h | h
      · exact h
      · rw [List.getElem?_eq_none h] at hf; cases hf
    have hi : C[pc.toNat] = i := by rw [List.getElem?_eq_getElem hk] at hf; simpa using hf
    obtain ⟨b, pre, post, hb, hPb, hpre⟩ := lay pc.toNat hk
    simp only [Nat.zero_add, hi] at hb
    have hpre' : pre.length = start C pc.toNat := hpre
    have hs1 := start_succ C hk
    rw [hi] at hs1
    cases i with
    | basic bb =>
      simp only [stepI, Prod.mk.injEq] at hst
      obtain ⟨rfl, rfl, rfl⟩ := hst
      simp only [lowerI,lowerUsing] at hb
      obtain ⟨R1, hseq⟩ := sim_basic hb hR hsafe
      have r1 := run_seq P post b pre t (by simp [hPb]) hseq
      obtain ⟨t', r2, R2, h2⟩ := ih (execL b t) (by omega) (by omega) R1
      have hl := lowerI_len (C := C) (pc := pc.toNat) (i := .basic bb) hb
      have e1 : ((pre.length : Int) + (b.length : Int)) = ((start C (pc + 1).toNat : Nat) : Int) := by
        rw [show (pc + 1).toNat = pc.toNat + 1 by omega, hs1, hpre', hl]; omega
      rw [e1] at r1
      have := r1.trans r2
      rw [hpre', hl] at this
      exact ⟨t', this, R2, h2⟩
    | bz r d =>
      obtain ⟨hr, o, ho, rfl⟩ := lowerI_bz hb
      obtain ⟨g0, g1, ho'⟩ := tgt_ok ho
      rw [show (pc.toNat : Int) = pc by omega] at g0 g1 ho'
      have hf' : fetchR P pre.length = some (.beq (5 + r) 0 o) := by rw [hPb]; simp [fetchR]
      simp only [stepI, Prod.mk.injEq] at hst
      obtain ⟨rfl, rfl, rfl⟩ := hst
      have hrd : t.rd (5 + r) = s.regs r := hR.rd hr
      have e0 : exec1 (.beq (5 + r) 0 o) t = t := rfl
      have hz0 : t.rd 0 = 0 := rfl
      by_cases hz : s.regs r = 0
      · simp only [hz, if_true] at ih ⊢
        obtain ⟨t', r2, R2, h2⟩ := ih t (by omega) (by omega) hR
        have hn : next (.beq (5 + r) 0 o) pre.length t = some (start C (pc + d).toNat) := by
          simp only [next, hrd, hz, hz0, if_true]; rw [hpre', ho']
          simp; omega
        have := (RSteps.one hf' hn).trans (e0 ▸ r2)
        rw [hpre'] at this
        exact ⟨t', by simpa [rvLen, Nat.add_comm] using this, R2, h2⟩
      · simp only [hz, if_false] at ih ⊢
        obtain ⟨t', r2, R2, h2⟩ := ih t (by omega) (by omega) hR
        have hn : next (.beq (5 + r) 0 o) pre.length t = some (start C (pc + 1).toNat) := by
          simp only [next, hrd, hz, hz0, if_true, if_false]
          rw [show (pc + 1).toNat = pc.toNat + 1 by omega, hs1, hpre']; simp [rvLen]
        have := (RSteps.one hf' hn).trans (e0 ▸ r2)
        rw [hpre'] at this
        exact ⟨t', by simpa [rvLen, Nat.add_comm] using this, R2, h2⟩
    | jmp d =>
      obtain ⟨o, ho, rfl⟩ := lowerI_jmp hb
      obtain ⟨g0, g1, ho'⟩ := tgt_ok ho
      rw [show (pc.toNat : Int) = pc by omega] at g0 g1 ho'
      have hf' : fetchR P pre.length = some (.j o) := by rw [hPb]; simp [fetchR]
      simp only [stepI, Prod.mk.injEq] at hst
      obtain ⟨rfl, rfl, rfl⟩ := hst
      have e0 : exec1 (.j o) t = t := rfl
      obtain ⟨t', r2, R2, h2⟩ := ih t (by omega) (by omega) hR
      have hn : next (.j o) pre.length t = some (start C (pc + d).toNat) := by
        simp only [next]; rw [hpre', ho']; simp; omega
      have := (RSteps.one hf' hn).trans (e0 ▸ r2)
      rw [hpre'] at this
      exact ⟨t', by simpa [rvLen, Nat.add_comm] using this, R2, h2⟩

/-- A run reaching the end of the Isa image stops on the halting `ecall`. -/
theorem sim_halt {C : List Instr} {P : List RInstr} (hP : lowerA C = .ok P) :
    fetchR P (start C C.length) = some .ecall := by
  obtain ⟨pre, h1, h2⟩ := (lowerFrom_layout C C 0 P hP).2
  rw [start_len, ← h2, h1]; simp [fetchR]

/-- End-to-end: a safe Isa run from 0 to the end of `C` with Isa cost `c` is an RV64 run of
`lowerA C` from 0 to its halting `ecall` retiring exactly `n` instructions (`n` the sum of
`rvLen` along the run; `minstret` is then `n + 1` counting the `ecall`), ending in a state
that represents the Isa result. -/
theorem lowerA_correct {C : List Instr} {P : List RInstr} {gp N : Nat} (hP : lowerA C = .ok P)
    {s s' : MSt} {c : Cost Res} {n : Nat} (h : SRun C N 0 s C.length s' c n) {t : RSt}
    (hR : Rel gp N s t) :
    Steps C 0 s C.length s' c ∧ ∃ t', RSteps P 0 t (start C C.length) t' n ∧ Rel gp N s' t' ∧
      fetchR P (start C C.length) = some .ecall := by
  obtain ⟨t', r, R, -⟩ := sim hP h t (by omega) (by omega) hR
  exact ⟨h.toSteps, t', by simpa [start] using r, R, sim_halt hP⟩

/-! ## Cost map: RV64 instructions per Isa instruction -/

theorem rvLen_add {rd a b : Nat} (h1 : rd ≤ 26) (h2 : a ≤ 26) (h3 : b ≤ 26) :
    rvLen (.basic (.add rd a b)) = 1 := by
  simp [rvLen, lowerB, reg, h1, h2, h3, bind, Except.bind, pure, Except.pure]
theorem rvLen_sub {rd a b : Nat} (h1 : rd ≤ 26) (h2 : a ≤ 26) (h3 : b ≤ 26) :
    rvLen (.basic (.sub rd a b)) = 4 := by
  simp [rvLen, lowerB, reg, h1, h2, h3, bind, Except.bind, pure, Except.pure]
theorem rvLen_ld {rd ra : Nat} (h1 : rd ≤ 26) (h2 : ra ≤ 26) : rvLen (.basic (.ld rd ra)) = 3 := by
  simp [rvLen, lowerB, reg, h1, h2, bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
theorem rvLen_st {ra rs : Nat} (h1 : ra ≤ 26) (h2 : rs ≤ 26) : rvLen (.basic (.st ra rs)) = 3 := by
  simp [rvLen, lowerB, reg, h1, h2, bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
theorem rvLen_fence : rvLen (.basic .fence) = 1 := rfl
theorem rvLen_bz (r : Nat) (d : Int) : rvLen (.bz r d) = 1 := rfl
theorem rvLen_jmp (d : Int) : rvLen (.jmp d) = 1 := rfl

theorem liS_len_pos (rd : Nat) : ∀ f v, 0 < f → 0 < (liS rd f v).length
  | f + 1, v, _ => by unfold liS; split; · simp
                      split; · simp
                      simp; omega

/-- `li` costs at least one RV64 instruction (its exact count is `rvLen`, data dependent). -/
theorem rvLen_li {rd n : Nat} (h1 : rd ≤ 26) (h2 : n < W) :
    1 ≤ rvLen (.basic (.li rd n)) := by
  have : lowerB (.li rd n) = .ok (liS (5 + rd) 12 (toS64 n)) := by
    simp [lowerB, reg, h1, bind, Except.bind, pure, Except.pure, Functor.map, Except.map]; omega
  simp only [rvLen, this]; exact liS_len_pos _ _ _ (by decide)

end FormLang.Backend.Rv64
