import FormLang.Sys.KInvoke

namespace FormLang.Sys.KAccess
open Isa KInvoke

/-- Data words consulted by `execB`, including the old word of a subword store.
Instruction fetch uses a separate immutable list. -/
def Reads (s : MSt) : Instr → Nat → Prop
  | .basic (.ld _ a), j => j = s.regs a
  | .basic (.ldw _ _ a), j | .basic (.stw _ a _), j => j = s.regs a / 8
  | _, _ => False

/-- Check a local obligation at each instruction, retaining its absolute pc. -/
private def Checks (P : Int → Instr → Prop) (k : Nat) : List Instr → Prop
  | [] => True
  | i :: is => P k i ∧ Checks P (k+1) is

private theorem checked {P C} (h : Checks P 0 C) {pc i} (hf : fetch C pc = some i) :
    P pc i := by
  obtain ⟨hn,hlen,he⟩ := fetch_some hf
  suffices ∀ k j : Nat, Checks P k C → C[j]? = some i → P (↑(k+j)) i by
    simpa [Int.toNat_of_nonneg hn] using this 0 pc.toNat h he
  clear h he hf hlen
  induction C with
  | nil => simp
  | cons a l ih =>
    intro k j hc hj
    cases j with
    | zero => simp at hj; subst i; exact hc.1
    | succ j =>
      rw [show k + j.succ = k+1+j by omega]
      exact ih _ _ hc.2 hj

private def Inv (p n g k : Nat) (pc : Int) (s : MSt) : Prop :=
  k ≤ n ∧ k ≤ g ∧ (pc ≠ 0 → s.regs 16 = 1) ∧
  s.regs 1 + (if pc = 8 then 1 else 0) = p+k ∧
  s.regs 2 + k ≤ n + (if pc = 8 ∨ pc = 9 then 1 else 0) ∧
  s.regs 3 + k ≤ g + (if pc = 8 ∨ pc = 9 ∨ pc = 10 then 1 else 0) ∧
  (pc = 6 ∨ pc = 7 ∨ pc = 8 ∨ pc = 9 → s.regs 2 ≠ 0) ∧
  (pc = 7 ∨ pc = 8 ∨ pc = 9 ∨ pc = 10 → s.regs 3 ≠ 0)

private def SafeStep (p n g : Nat) (pc : Int) (i : Instr) : Prop :=
  ∀ k s, Inv p n g k pc s →
    (∀ j, Reads s i j → j = p+k ∧ k < min n g) ∧
    let next := stepI i pc s
    Inv p n g (k + next.2.2.get .load) next.1 next.2.1

set_option maxHeartbeats 2000000 in
private theorem guest_check (p n g : Nat) : Checks (SafeStep p n g) 0 guestCode := by
  conv => arg 3; cbv
  repeat' first | exact True.intro | apply And.intro
  all_goals
    intro k s h
    simp [Inv, Reads, stepI, execB, upd, bcost, brC, mk] at h ⊢
    try exact h
    repeat' split
    all_goals omega

def Writes (s : MSt) : Instr → Nat → Prop
  | .basic (.st a _), j => j = s.regs a
  | .basic (.stw _ a _), j => j = s.regs a / 8
  | _, _ => False

private theorem propagate {C : List Instr} {pc s pc' t c} (path : Steps C pc s pc' t c)
    (resource : Res) (P : Nat → Int → MSt → Prop)
    (preserve : ∀ {j i}, fetch C j = some i → ∀ k m, P k j m →
      let next := stepI i j m
      P (k + next.2.2.get resource) next.1 next.2.1)
    (k : Nat) (start : P k pc s) : P (k + c.get resource) pc' t := by
  induction path generalizing k with
  | refl => simpa
  | step hf he _ ih =>
    have a := preserve hf k _ start
    rw [he] at a
    rw [Cost.add_get,← Nat.add_assoc]
    exact ih _ a

private theorem no_stores : Checks (fun _ i => ∀ s j, ¬Writes s i j) 0 guestCode := by
  conv => arg 3; cbv
  repeat' first | exact True.intro | apply And.intro | exact fun _ _ e => e

/-- A load is exactly the next word of the request, never padding or peer data.
No termination, success, valid opcode, or initialized scratch assumption. -/
theorem guest_prefix {s t : MSt} {pc c i} (path : Steps guestCode 0 s pc t c)
    (hf : fetch guestCode pc = some i) (j : Nat) :
    (Reads t i j → j = s.regs 1 + c.get .load ∧ c.get .load < min (s.regs 2) (s.regs 3)) ∧
    ¬ Writes t i j := by
  let p := s.regs 1
  let n := s.regs 2
  let g := s.regs 3
  have a := guest_check p n g
  have inv := propagate path .load (Inv p n g) (fun f k m h => (checked a f k m h).2)
    0 (by simp [Inv,p,n,g])
  rw [Nat.zero_add] at inv
  exact ⟨(checked a hf _ t inv).1 j, checked no_stores hf t j⟩

private def ResetInv (p n k : Nat) (pc : Int) (s : MSt) : Prop :=
  k ≤ n ∧ (pc < 4 → k = 0) ∧ (pc ≥ 1 → s.regs 16 = 1) ∧ (pc ≥ 2 → s.regs 17 = 0) ∧
  (pc ≥ 3 → s.regs 18 + k = n + (if pc = 6 ∨ pc = 7 then 1 else 0)) ∧
  (pc ≥ 4 → s.regs 19 + (if pc = 6 then 1 else 0) = p+k) ∧
  (pc = 5 → s.regs 18 ≠ 0) ∧ (pc = 7 → s.regs 18 ≠ 0) ∧
  s.regs 0 = p ∧ s.regs 1 = n

private def ResetStep (p n : Nat) (pc : Int) (i : Instr) : Prop :=
  ∀ k s, ResetInv p n k pc s →
    (∀ j, ¬ Reads s i j ∧ (Writes s i j → j = p+k ∧ k < n)) ∧
    let next := stepI i pc s
    ResetInv p n (k + next.2.2.get .store) next.1 next.2.1

private theorem reset_check (p n : Nat) : Checks (ResetStep p n) 0 resetCode := by
  conv => arg 3; cbv
  repeat' first | exact True.intro | apply And.intro
  all_goals
    intro k s h
    simp [ResetInv, Reads, Writes, stepI, execB, upd, bcost, brC, mk] at h ⊢
    try exact h
    repeat' split
    all_goals omega

theorem reset_prefix {s t : MSt} {pc c i} (path : Steps resetCode 0 s pc t c)
    (hf : fetch resetCode pc = some i) (j : Nat) :
    ¬ Reads t i j ∧ (Writes t i j → j = s.regs 0 + c.get .store ∧ c.get .store < s.regs 1) := by
  have a := reset_check (s.regs 0) (s.regs 1)
  have inv := propagate path .store (ResetInv (s.regs 0) (s.regs 1))
    (fun f k m h => (checked a f k m h).2) 0 (by simp [ResetInv])
  rw [Nat.zero_add] at inv
  exact (checked a hf _ t inv).1 j

end FormLang.Sys.KAccess
