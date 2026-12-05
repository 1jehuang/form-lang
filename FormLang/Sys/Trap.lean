import FormLang.Sys.Core
import FormLang.Sys.Tlb

/-!
# Trap entry/exit and context switch in `Sys`, with exact cost

Registers `0 .. k-1` are the user context; register `S ≥ k` is the kernel
scratch register (on RISC-V: the one swapped through `sscratch`). A context
frame is `k` consecutive words at `fr`.

* `save fr S k`: `k × (li S (fr+i); st S i)`. `save_spec`: the frame holds
  the registers, nothing else in memory changes, registers other than `S` are
  untouched. Exact cost `save_cost`: `mk (2k) 0 k 0`.
* `restore fr S k`: `k × (li S (fr+i); ld i S)`. `restore_spec`, exact cost
  `mk (2k) k 0 0`.
* `trap_roundtrip`: trap entry, **any** handler (loops, `asm`, anything) that
  leaves the frame alone, trap exit: the user gets every context register back.
  Cost is exactly entry + handler + exit.
* `switch`: save to `a`, `sfence`, restore from `b`. `switch_spec`: the new
  context is loaded, the old one is saved. Exact cost `mk (4k+1) k k 0 1`.
  The fence is the one `Tlb.fence_necessary` proves cannot be dropped when the
  address space changes; `switch_tlb_flushed` shows it leaves the TLB empty.
* `sys_switch`: the same, as a `Sys` program, carried to the ISA at exact cost.
-/

set_option linter.deprecated false

namespace FormLang.Sys.Trap
open Isa Sys

def save (fr S : Nat) : Nat → Stmt
  | 0 => .skip
  | i + 1 => .seq (save fr S i) (.seq (.basic (.li S (fr + i))) (.basic (.st S i)))

def restore (fr S : Nat) : Nat → Stmt
  | 0 => .skip
  | i + 1 => .seq (restore fr S i) (.seq (.basic (.li S (fr + i))) (.basic (.ld i S)))

theorem save_straight (fr S : Nat) : ∀ k, Straight (save fr S k) = true
  | 0 => rfl
  | k + 1 => by simp [save, Straight, save_straight fr S k]

theorem restore_straight (fr S : Nat) : ∀ k, Straight (restore fr S k) = true
  | 0 => rfl
  | k + 1 => by simp [restore, Straight, restore_straight fr S k]

theorem save_cost (fr S k : Nat) : scost (save fr S k) = mk (2 * k) 0 k 0 := by
  induction k with
  | zero => apply cost_ext <;> rfl
  | succ k ih =>
    apply cost_ext <;> simp [save, scost, ih, bcost, mk] <;> omega

theorem restore_cost (fr S k : Nat) : scost (restore fr S k) = mk (2 * k) k 0 0 := by
  induction k with
  | zero => apply cost_ext <;> rfl
  | succ k ih =>
    apply cost_ext <;> simp [restore, scost, ih, bcost, mk] <;> omega

/-- **Save.** Frame word `fr + j` holds register `j` (`j < k`); every other word
and every register except the scratch `S` is unchanged. -/
theorem save_spec (fr S : Nat) (st : MSt) : ∀ k, k ≤ S →
    (∀ j, j ≠ S → (srun (save fr S k) st).regs j = st.regs j) ∧
    (∀ a, (srun (save fr S k) st).mem a =
      if fr ≤ a ∧ a < fr + k then st.regs (a - fr) else st.mem a)
  | 0, _ => ⟨fun _ _ => rfl, fun a => by rw [if_neg (by omega)]; rfl⟩
  | k + 1, hk => by
    obtain ⟨hr, hm⟩ := save_spec fr S st k (by omega)
    refine ⟨fun j hj => ?_, fun a => ?_⟩
    · simp only [save, srun, execB, upd, if_neg hj]; exact hr j hj
    · simp only [save, srun, execB, upd, ↓reduceIte]
      rw [if_neg (show k ≠ S by omega), hr k (by omega)]
      by_cases ha : a = fr + k
      · subst ha; simp
      · rw [if_neg ha, hm]
        by_cases h1 : fr ≤ a ∧ a < fr + k
        · rw [if_pos h1, if_pos (by omega)]
        · rw [if_neg h1, if_neg (by omega)]

/-- **Restore.** Register `j < k` gets frame word `fr + j`; memory is unchanged;
other registers except `S` keep their values. -/
theorem restore_spec (fr S : Nat) (st : MSt) : ∀ k, k ≤ S →
    (∀ j, j ≠ S → (srun (restore fr S k) st).regs j =
      if j < k then st.mem (fr + j) else st.regs j) ∧
    (srun (restore fr S k) st).mem = st.mem
  | 0, _ => ⟨fun j _ => by rw [if_neg (by omega)]; rfl, rfl⟩
  | k + 1, hk => by
    obtain ⟨hr, hm⟩ := restore_spec fr S st k (by omega)
    refine ⟨fun j hj => ?_, hm⟩
    simp only [restore, srun, execB, upd, ↓reduceIte, hm]
    by_cases e : j = k
    · subst e; simp
    · rw [if_neg e, if_neg hj, hr j hj]
      by_cases h1 : j < k
      · rw [if_pos h1, if_pos (by omega)]
      · rw [if_neg h1, if_neg (by omega)]

/-- **Trap round trip.** Entry saves the context to frame `fr`, the handler
runs (any program, any cost) leaving the frame words alone, exit restores. The
user sees all `k` context registers exactly as before the trap, and the cost is
exactly entry + handler + exit. -/
theorem trap_roundtrip (fr S k : Nat) (hk : k ≤ S) (h : Stmt) {st st' : MSt} {ch : Cost Res}
    (hh : Eval h (srun (save fr S k) st) st' ch)
    (hframe : ∀ j, j < k → st'.mem (fr + j) = (srun (save fr S k) st).mem (fr + j)) :
    ∃ fin, Eval (.seq (.seq (save fr S k) h) (restore fr S k)) st fin
        (mk (2 * k) 0 k 0 + ch + mk (2 * k) k 0 0) ∧
      ∀ j, j < k → fin.regs j = st.regs j := by
  refine ⟨srun (restore fr S k) st', ?_, fun j hj => ?_⟩
  · rw [← save_cost fr S k, ← restore_cost fr S k]
    exact .seq (.seq (straight_eval _ (save_straight _ _ _) _) hh)
      (straight_eval _ (restore_straight _ _ _) _)
  · rw [(restore_spec fr S st' k hk).1 j (by omega), if_pos hj, hframe j hj,
      (save_spec fr S st k hk).2, if_pos (by omega)]
    simp

/-- Context switch: save the running context to `a`, fence (new address
space), load the next context from `b`. -/
def switch (a b S k : Nat) : Stmt := .seq (.seq (save a S k) (.basic .fence)) (restore b S k)

theorem switch_cost (a b S k : Nat) : scost (switch a b S k) = mk (4 * k + 1) k k 0 1 := by
  apply cost_ext <;> simp [switch, scost, save_cost, restore_cost, bcost, mk] <;> omega

theorem switch_straight (a b S k : Nat) : Straight (switch a b S k) = true := by
  simp [switch, Straight, save_straight, restore_straight]

/-- **Context switch, exactly.** For disjoint frames, the new context comes
from frame `b`, the old one lands in frame `a`. -/
theorem switch_spec (a b S k : Nat) (hk : k ≤ S) (hd : a + k ≤ b ∨ b + k ≤ a) (st : MSt) :
    (∀ j, j < k → (srun (switch a b S k) st).regs j = st.mem (b + j)) ∧
    (∀ j, j < k → (srun (switch a b S k) st).mem (a + j) = st.regs j) := by
  have hs := save_spec a S st k hk
  have hr := restore_spec b S (srun (save a S k) st) k hk
  simp only [switch, srun, execB]
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · rw [hr.1 j (by omega), if_pos hj, hs.2, if_neg (by omega)]
  · rw [hr.2, hs.2, if_pos (by omega)]; simp

/-- The switch's fence leaves the TLB empty on the TLB machine, whatever was
cached, so the next context cannot use a stale translation (cf.
`Tlb.fence_necessary`). -/
theorem switch_tlb_flushed (ptb : Nat) (t : Tlb.TSt) (v : Nat) :
    (Tlb.execT ptb .fence t).1.tlb v = none := rfl

/-! ## As `Sys` programs -/

def trapEntry (fr S k : Nat) : Sys Unit := emit (save fr S k)
def trapExit (fr S k : Nat) : Sys Unit := emit (restore fr S k)
def ctxSwitch (a b S k : Nat) : Sys Unit := emit (switch a b S k)

theorem trapEntry_cost (fr S k : Nat) : costOf (trapEntry fr S k) = mk (2 * k) 0 k 0 :=
  save_cost fr S k
theorem trapExit_cost (fr S k : Nat) : costOf (trapExit fr S k) = mk (2 * k) k 0 0 :=
  restore_cost fr S k
theorem ctxSwitch_cost (a b S k : Nat) : costOf (ctxSwitch a b S k) = mk (4 * k + 1) k k 0 1 :=
  switch_cost a b S k

/-- **On the ISA.** The compiled context switch runs from every state to the
switched state at exactly `mk (4k+1) k k 0 1`. -/
theorem sys_switch (a b S k : Nat) (st : MSt) :
    Steps (compile (gen (ctxSwitch a b S k))) 0 st (compile (gen (ctxSwitch a b S k))).length
      (srun (switch a b S k) st) (mk (4 * k + 1) k k 0 1) := by
  rw [← ctxSwitch_cost]; exact sys_straight (ctxSwitch a b S k) (switch_straight a b S k) st

/-- Example: a 31-register RISC-V-sized context costs 125 instructions, 31
loads, 31 stores and one flush. -/
example : costOf (ctxSwitch 0x8000 0x9000 31 31) = mk 125 31 31 0 1 := ctxSwitch_cost ..

end FormLang.Sys.Trap
