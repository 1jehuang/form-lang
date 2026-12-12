import FormLang.Sys.Tlb

/-!
# Checked physical updates of a one-level `Tlb.walk` table

`mapCode` replaces, `unmapCode` clears (idempotently). Trusted kernel inputs:
r0 current table root, r3/r4 owned physical interval [lo,hi), r5 table length.
r1 virtual index and r2 requested physical word are untrusted. Return r16 = 1
on success, 0 on rejection. Only r16..18 can change. Addresses are word indices.
The caller supplies exclusive table access, an allocated table disjoint from
user memory and, for RV64, representable words and nonwrapping backing addresses
(including GP + 8 * index). Only accepted indices participate in address addition.

Zero is reserved. `Tlb.walk` itself does NOT fault on zero: consumers must
check presence (or reject zero by ownership bounds) and check virtual bounds.
These are physical Sys operations, not stores translated through the edited table.
Success issues `.fence` immediately after the store. Assume local invalidation
as in `Tlb.execT`, no intervening access, and external synchronization/shootdown
for other CPUs before reuse. Costs are Sys resources, not hardware cycles.
-/

namespace FormLang.Sys.KMap
open Isa

/-- `put = true` selects map at code-generation time. -/
def accepted (put : Bool) (s : MSt) : Bool :=
  decide (s.regs 1 < s.regs 5) && (!put ||
    decide (0 < s.regs 2 ∧ s.regs 3 ≤ s.regs 2 ∧ s.regs 2 < s.regs 4))

def entry (put : Bool) (s : MSt) : Nat := if put then s.regs 2 else 0

def slot (s : MSt) : Nat := s.regs 0 + s.regs 1

/-- Saturating subtraction clears the success bit for each failed test.
No increment of a potentially maximal input, nor sum of error magnitudes. -/
def check (put : Bool) : Stmt :=
  let vs : List Basic := [.li 17 1, .sub 18 5 1, .sub 18 17 18, .sub 16 17 18]
  let ps : List Basic := [.sub 18 17 2, .sub 16 16 18, .sub 18 3 2, .sub 16 16 18,
    .sub 18 4 2, .sub 18 17 18, .sub 16 16 18]
  (vs ++ if put then ps else []).foldl (fun c b => .seq c (.basic b)) .skip

/-- On accepted unmap, r18 is the zero virtual-bound error bit. -/
def writePte (put : Bool) : Stmt :=
  .seq (.basic (.add 17 0 1)) (.seq (.basic (.st 17 (if put then 2 else 18))) (.basic .fence))

def code (put : Bool) : Stmt :=
  .seq (check put) (.ifz 16 .skip (writePte put))

def mapCode : Stmt := code true
def unmapCode : Stmt := code false

def cost (put ok : Bool) : Cost Res :=
  let n := if put then 11 else 4
  if ok then mk (n + 5) 0 1 2 1 else mk (n + 1) 0 0 1

def Preserved (s t : MSt) : Prop :=
  ∀ r, r < 16 ∨ 18 < r → t.regs r = s.regs r

private theorem bit (n : Nat) : 1 - n = if n = 0 then 1 else 0 := by
  cases n <;> simp

private theorem check_spec (put : Bool) (s : MSt) :
    let t := srun (check put) s
    t.mem = s.mem ∧ Preserved s t ∧ t.regs 16 = (accepted put s).toNat ∧
    (accepted put s = true → t.regs (if put then 2 else 18) = entry put s) := by
  cases put <;> simp [check, srun, execB, upd, accepted, entry, Preserved, Bool.toNat]
  all_goals
    repeat' apply And.intro
  all_goals
    first
    | intro r hr; simp [show r ≠ 16 by omega, show r ≠ 17 by omega, show r ≠ 18 by omega]
    | (try simp only [Nat.sub_sub]); simp [bit, Nat.sub_eq_zero_iff_le,
        Nat.pos_iff_ne_zero, and_assoc]

/-- Exact result including the entire memory, not just the selected entry. -/
def Result (put : Bool) (s t : MSt) : Prop :=
  Preserved s t ∧ t.regs 16 = (accepted put s).toNat ∧
  t.mem = if accepted put s then upd s.mem (slot s) (entry put s) else s.mem

theorem run (put : Bool) (s : MSt) :
    ∃ t, Eval (code put) s t (cost put (accepted put s)) ∧ Result put s t := by
  let x := srun (check put) s
  obtain ⟨hm, hr, hb, hv⟩ := check_spec put s
  have hc := straight_eval (check put) (by cases put <;> rfl) s
  cases h : accepted put s with
  | false =>
    rw [h] at hb
    refine ⟨x, ?_, hr, by rw [h]; exact hb, by rw [h]; exact hm⟩
    have eq : cost put false = scost (check put) + (brC + 0) := by cases put <;> simp_cost
    rw [eq]
    exact .seq hc (.ifz_z hb (eval_skip _))
  | true =>
    rw [h] at hb
    have hw := straight_eval (writePte put) (by rfl) x
    refine ⟨srun (writePte put) x, ?_, ?_, ?_, ?_⟩
    · have eq : cost put true = scost (check put) + (brC + scost (writePte put) + brC) := by
        cases put <;> simp_cost
      rw [eq]
      exact .seq hc (.ifz_nz (by rw [hb]; decide) hw)
    · intro r hne
      simp [writePte, srun, execB, upd, show r ≠ 17 by omega, x, hr r hne]
    · simp [writePte, srun, execB, upd, x, hb, h]
    · have ne : (if put then 2 else 18 : Nat) ≠ 17 := by cases put <;> decide
      have src : upd x.regs 17 (x.regs 0 + x.regs 1) (if put then 2 else 18) = entry put s := by
        simp [upd, ne, x, hv h]
      simp only [writePte, srun, execB, src, h, ite_true]
      simp [upd, slot, x, hm, hr 0 (by decide), hr 1 (by decide)]

theorem run_isa (put : Bool) (s : MSt) :
    ∃ t, Steps (compile (code put)) 0 s (compile (code put)).length t
      (cost put (accepted put s)) ∧ Result put s t := by
  obtain ⟨t, he, hr⟩ := run put s
  exact ⟨t, compile_run he, hr⟩

variable {put : Bool} {s t : MSt}

theorem Result.reject (h : Result put s t) (bad : accepted put s = false) :
    t.regs 16 = 0 ∧ t.mem = s.mem := by simp [h.2.1, h.2.2, bad]

theorem Result.success (h : Result put s t) (ok : accepted put s = true) :
    t.regs 16 = 1 ∧ Tlb.walk (s.regs 0) t (s.regs 1) = entry put s := by
  simp [h.2.1, Tlb.walk, h.2.2, ok, upd, slot]

/-- Protects even unrelated memory, including disjoint tables. -/
theorem Result.frame (h : Result put s t) (a : Nat) (hne : a ≠ slot s) :
    t.mem a = s.mem a := by
  rw [h.2.2]; split <;> simp [upd, hne]

theorem Result.other (h : Result put s t) (v : Nat) (hne : v ≠ s.regs 1) :
    Tlb.walk (s.regs 0) t v = Tlb.walk (s.regs 0) s v :=
  h.frame _ (by simp [slot, hne])

theorem Result.outside (h : Result put s t) (a : Nat)
    (ha : a < s.regs 0 ∨ s.regs 0 + s.regs 5 ≤ a) : t.mem a = s.mem a := by
  cases ok : accepted put s with
  | false => rw [(h.reject ok).2]
  | true =>
    have hv : s.regs 1 < s.regs 5 := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1
    exact h.frame a (by unfold slot; omega)

/-- Every present translation in the table belongs to the authorized range. -/
def Safe (s : MSt) : Prop := ∀ v, v < s.regs 5 →
  let p := Tlb.walk (s.regs 0) s v
  p = 0 ∨ (s.regs 3 ≤ p ∧ p < s.regs 4)

theorem Result.safe (h : Result put s t) (hs : Safe s) : Safe t := by
  unfold Safe
  rw [h.1 5 (by decide), h.1 0 (by decide), h.1 3 (by decide), h.1 4 (by decide)]
  intro v hv
  by_cases he : v = s.regs 1
  · subst v
    cases ok : accepted put s with
    | false => simpa only [Tlb.walk, (h.reject ok).2] using hs _ hv
    | true =>
      rw [(h.success ok).2]
      cases put with
      | false => exact .inl rfl
      | true =>
        simp [accepted] at ok
        exact .inr ok.2.2
  · rw [h.other v he]; exact hs v hv

/-- Local post-store invalidation: even an arbitrary stale cache will walk
exactly the new entry on the next translation. This applies the TLB semantics
only to the fence, not to the kernel's physical store. -/
theorem Result.after_fence (h : Result put s t) (ok : accepted put s = true)
    (cache : Nat → Option Nat) :
    let root := s.regs 0
    let u := (Tlb.execT root .fence ⟨t, cache⟩).1
    Tlb.Coh root u ∧ (Tlb.xl root u (s.regs 1)).1 = entry put s := by
  exact ⟨Tlb.coh_fence _ _, (h.success ok).2⟩

end FormLang.Sys.KMap
