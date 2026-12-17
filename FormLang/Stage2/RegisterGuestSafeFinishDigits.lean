import FormLang.Stage2.RegisterGuestSafetyCuts
import FormLang.Stage2.RegisterGuestEmitTables

/-!
# Bounds of the assembler's unsigned decimal printer

The printer reads the actual power table. At the largest link, a full
word is less than 10^20. At any other stopping link the comparison with
the next power gives the same invariant. Each subtraction therefore uses
up one of ten units of headroom for the ASCII digit counter. The write
and separator checks protect each individual output cell, even on late
failure. No division operation or success of the printer is assumed.
-/
namespace FormLang.Stage2.RegisterGuest.Safety.Finish
open Emit (Powers)

/-- Only references in unvisited rows must still point into the trie.
After patching an already-visited row, its second word can instead be 1. -/
def Pending (heap first pc : Nat) (m : Nat → Nat) :=
  ∀ a, first ≤ a → a < pc → a % 4 = 0 → m a = 7 → m (a+1) = 0 ∨ Node heap (m (a+1))

structure Page (heap first pc cursor stop : Nat) (m : Nat → Nat) : Prop where
  heap_hi : heap ≤ 3000000
  labels : Labels heap m
  rows : Pending heap first pc m
  powers : Powers m
  lo : 10000 ≤ first
  hi : first ≤ pc
  pc_hi : pc ≤ 75536
  align : first % 4 = 0
  pc_align : pc % 4 = 0
  cursor_lo : 1048576 ≤ cursor
  limit : stop ≤ 1500000

abbrev Live (heap first : Nat) (s : St) :=
  Page heap first (s.regs R.pc) (s.regs R.cursor) (s.regs R.start) s.mem

def Writing (heap first p field : Nat) (s : St) :=
  Live heap first s ∧ s.regs R.p = p ∧ s.regs R.field = field

def Printed (heap first p field : Nat) :=
  ∀ {s}, Writing heap first p field s → Guard B.next_field s

variable {heap first pc cursor stop p field a v : Nat} {m : Nat → Nat} {s : St}

theorem Page.put (h : Page heap first pc cursor stop m)
    (low : 5120 ≤ a) (high : a < 2000000) (outside : a < first ∨ pc ≤ a) :
    Page heap first pc cursor stop (Isa.upd m a v) := by
  refine ⟨h.heap_hi,h.labels.put high,?_,?_,h.lo,h.hi,h.pc_hi,h.align,h.pc_align,h.cursor_lo,h.limit⟩
  · intro i lo hi aligned
    have := h.pc_align
    rw [Isa.upd,ite_eq_right (by omega),Isa.upd,ite_eq_right (by omega)]
    exact h.rows i lo hi aligned
  · intro i hi
    rw [Isa.upd,ite_eq_right (by omega)]
    exact h.powers i hi

theorem Page.push (h : Page heap first pc cursor stop m) (room : cursor < stop) :
    Page heap first pc (cursor+1) stop (Isa.upd m cursor v) := by
  have := h.cursor_lo
  have := h.limit
  have := h.pc_hi
  have next := h.put (a := cursor) (v := v) (by omega) (by omega) (.inr (by omega))
  exact ⟨next.heap_hi,next.labels,next.rows,next.powers,next.lo,next.hi,next.pc_hi,
    next.align,next.pc_align,Nat.le_succ_of_le next.cursor_lo,next.limit⟩

private theorem quotient (fuel : Nat) {k : Nat} (h : Writing heap first p field s)
    (link : s.regs R.link = 5100+k) (hi : k ≤ 19)
    (small : s.regs R.val < 10^k * fuel) (digit : s.regs R.ch + fuel ≤ 58)
    (write : ∀ {t}, Writing heap first p field t → t.regs R.link = 5100+k →
      t.regs R.val < 10^k → Guard B.write t) : Guard B.quotient s := by
  induction fuel generalizing s with
  | zero => rw [Nat.mul_zero] at small; omega
  | succ fuel ih =>
    have power : s.mem (s.regs R.link) = 10^k := link ▸ h.1.powers k hi
    refine .branch (l := .write) (by reg_bounds) ?_ ?_
    · intro hit
      have lt : s.regs R.val < s.mem (s.regs R.link) := of_decide_eq_true hit
      exact write h link (power ▸ lt)
    · intro miss
      have ge : s.mem (s.regs R.link) ≤ s.regs R.val := Nat.le_of_not_lt (of_decide_eq_false miss)
      refine .assign (by reg_bounds) (.assign (by reg_bounds) (.jump (l := .quotient) (ih h link ?_ ?_)))
      · change s.regs R.val - s.mem (s.regs R.link) < 10^k * fuel
        rw [Nat.mul_succ] at small; omega
      · change s.regs R.ch + 1 + fuel ≤ 58; omega

private def pushed (s : St) :=
  let t := store s (s.regs R.cursor) (s.regs R.ch)
  setReg (setReg t R.cursor (s.regs R.cursor+1)) R.link (s.regs R.link-1)

private theorem decimal {k : Nat} (h : Writing heap first p field s) (next : Printed heap first p field)
    (link : s.regs R.link = 5100+k) (hi : k ≤ 19) (small : s.regs R.val < 10^(k+1)) :
    Guard B.decimal s := by
  induction k using Nat.strongRecOn generalizing s with
  | ind k ih =>
    rw [Nat.pow_succ] at small
    refine .assign trivial (.label (quotient 10 h link hi small (show 48 + 10 ≤ 58 by decide) ?_))
    intro t atDigit pos rem
    refine .check ⟨trivial,trivial⟩ ?_
    intro hit
    have room : t.regs R.cursor < t.regs R.start := Nat.lt_of_not_ge (of_decide_eq_false hit)
    have := atDigit.1.limit
    have after : Writing heap first p field (pushed t) := ⟨atDigit.1.push room,atDigit.2⟩
    refine .store (by reg_bounds) (.assign (by reg_bounds) (.assign ⟨trivial,trivial⟩
      (.branch (l := .decimal) ⟨trivial,trivial⟩ ?_ (fun _ => next after))))
    intro more
    have test : 5100 ≤ t.regs R.link - 1 := of_decide_eq_true more
    cases k with
    | zero => omega
    | succ j =>
      refine ih j (by omega) after ?_ (by omega) rem
      change t.regs R.link - 1 = 5100+j; omega

private theorem highest (fuel : Nat) {k : Nat} (h : Writing heap first p field s)
    (next : Printed heap first p field) (link : s.regs R.link = 5100+k) (last : k+fuel = 19) :
    Guard B.highest s := by
  induction fuel generalizing k s with
  | zero =>
    have stop : s.regs R.link = 5119 := by omega
    refine .yes (l := .decimal) ⟨trivial,trivial⟩ (decide_eq_true stop) (.withFits fun fit => ?_)
    refine decimal h next link (by omega) ?_
    rw [show k = 19 by omega]
    exact Nat.lt_trans (fit.regs R.val) (by decide)
  | succ fuel ih =>
    have more : s.regs R.link ≠ 5119 := by omega
    refine .no (l := .decimal) ⟨trivial,trivial⟩ (decide_eq_false more)
      (.branch (l := .decimal) (by reg_bounds) ?_ ?_)
    · intro hit
      have lt : s.regs R.val < s.mem (s.regs R.link + 1) := of_decide_eq_true hit
      rw [link,Nat.add_assoc,h.1.powers _ (by omega)] at lt
      exact decimal h next link (by omega) lt
    · intro _
      exact .assign (by reg_bounds) (.jump (l := .highest)
        (ih (k := k+1) h (congrArg (· + 1) link) (by omega)))

theorem separate (h : Writing heap first p field s) (next : Printed heap first p field) :
    Guard B.separate s := by
  refine .check ⟨trivial,trivial⟩ ?_
  intro hit
  have room : s.regs R.cursor < s.regs R.start := Nat.lt_of_not_ge (of_decide_eq_false hit)
  have := h.1.limit
  exact .store (by reg_bounds) (.assign (by reg_bounds) (.assign trivial
    (.label (highest 19 (k := 0) ⟨h.1.push room,h.2⟩ next rfl rfl))))

end FormLang.Stage2.RegisterGuest.Safety.Finish
