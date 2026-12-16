import FormLang.Stage2.SimdGuestCode

/-!
# Slot 37 never stores to the Linux command port

The host slot's store trailer compares EAX with 9999. The ordinary
`ReachableSafe` bound already ensures the full address fits in EAX. Here
we prove the other half, an independent **lower** bound on every store.
A small inductive certificate checks the actual lowered rows, including
both successors of every conditional. No high initial registers, input
values, or successful traversal of the named program are assumed.
-/
namespace FormLang.Stage2.SimdGuest.Address
open Isa

/-- Which long-lived pointers have been initialized? The PC ranges are a
certificate, not assumptions: each edge and definition is checked below. -/
private def pointers (pc : Nat) : List Nat :=
  if pc < 10 then []
  else if pc < 49 then [0]           -- plan
  else if pc < 52 then [1]           -- image
  else if pc < 167 then [2]          -- body
  else if pc < 168 then [4]          -- rv
  else if pc < 762 then [4, 6]       -- rv, out
  else if pc < 779 then [6]
  else if pc < 876 then [6, 16]      -- out, j
  else if pc < 878 then [6]
  else if pc < 893 then [20]         -- limit
  else []

/-- The first expression temporary is an address only between its last
initialization and its consuming store, not at every source boundary. -/
private def scratch (k : Nat) : Bool :=
  if k < 9 then k % 3 != 0
  else if k < 105 then false
  else if k < 114 then k % 3 != 0
  else if k < 139 then 129 ≤ k && k ≤ 130
  else if k < 163 then k % 3 != 1
  else if k < 561 then 171 ≤ k && k ≤ 174
  else if k < 642 then k ≤ 563
  else if k < 676 then 2 ≤ k % 4
  else if k < 700 then 679 ≤ k && k ≤ 685
  else if k < 742 then
    k ≤ 702 || (705 ≤ k && k ≤ 707) || (710 ≤ k && k ≤ 711) ||
    (714 ≤ k && k ≤ 715) || (718 ≤ k && k ≤ 720) || (723 ≤ k && k ≤ 724) ||
    (727 ≤ k && k ≤ 729) || 739 ≤ k
  else if k < 852 then k == 746 || k == 749 || k == 752
  else k ≤ 853 || (861 ≤ k && k ≤ 862) || (869 ≤ k && k ≤ 870) ||
    (894 ≤ k && k ≤ 896) || (898 ≤ k && k ≤ 900)

private def live (k : Nat) := if scratch k then 22 :: pointers k else pointers k

def High (pc : Int) (s : MSt) := ∀ r ∈ live pc.toNat, 9999 < s.regs r

theorem initial (s : MSt) : High 0 s := by
  intro r h
  exact False.elim (List.not_mem_nil h)

private def after (rs : List Nat) (r : Nat) : Basic → Bool
  | .li d v => if r = d then 9999 < v else rs.contains r
  | .add d a b => if r = d then rs.contains a || rs.contains b else rs.contains r
  | .sub d .. | .ld d .. | .ldw _ d .. => r != d && rs.contains r
  | _ => rs.contains r

private def available (rs : List Nat) (dest : Int) := (live dest.toNat).all rs.contains

private def stores (k : Nat) : Basic → Bool
  | .st a _ => (live k).contains a
  | .stw .. => false
  | _ => true

private def check (k : Nat) : Instr → Bool
  | .basic b => stores k b && (live (k+1)).all fun r => after (live k) r b
  | .jmp d => available (live k) (k+d)
  | .bz _ d => available (live k) (k+d) && available (live k) (k+1 : Int)

private def checks : Nat → List Instr → Bool
  | _, [] => true
  | k, i :: is => check k i && checks (k+1) is

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem certified : checks 0 (NamedControl.render B.entry) = true := by decide +kernel

private theorem checks_at {k : Nat} {code : List Instr} (ok : checks k code = true)
    (i : Nat) (hi : i < code.length) : check (k+i) code[i] = true := by
  induction code generalizing i k with
  | nil => simp at hi
  | cons op ops ih =>
    rw [checks, Bool.and_eq_true] at ok
    cases i with
    | zero => exact ok.1
    | succ i =>
      rw [List.getElem_cons_succ,show k+(i+1) = k+1+i by omega]
      exact ih ok.2 _ (by simpa using hi)

variable {pc : Int} {s : MSt} {i : Instr}

private theorem kept (high : High pc s) (r : Nat) (b : Basic)
    (ok : after (live pc.toNat) r b = true) : 9999 < (execB b s).regs r := by
  have use (q : Nat) (h : (live pc.toNat).contains q = true) := high q (List.contains_iff_mem.mp h)
  cases b with
  | li d v =>
    by_cases e : r = d
    · simpa [after, e, execB, upd] using ok
    · simp only [execB, upd, ite_eq_right e]
      exact use _ (by simpa only [after,ite_eq_right e] using ok)
  | add d a b =>
    by_cases e : r = d
    · simp only [after, ite_eq_left e, Bool.or_eq_true] at ok
      rw [execB]; simp only [upd, ite_eq_left e]
      rcases ok with l | h
      · have := use a l; omega
      · have := use b h; omega
    · simp only [execB, upd, ite_eq_right e]
      exact use _ (by simpa only [after,ite_eq_right e] using ok)
  | sub | ld | ldw =>
    simp only [after, Bool.and_eq_true, bne_iff_ne] at ok
    simp only [execB, upd, ite_eq_right ok.1]
    exact use _ ok.2
  | st | fence | stw => exact use _ ok

/-- The step's actual store, if any, and the address invariant at the
actual successor, for every possible control path through this module. -/
theorem step (high : High pc s) (get : fetch (NamedControl.render B.entry) pc = some i) :
    (∀ a b, i = .basic (.st a b) → 9999 < s.regs a) ∧ High (stepI i pc s).1 (stepI i pc s).2.1 := by
  obtain ⟨lo,hi,hit⟩ := fetch_some get
  have ok := checks_at certified _ hi
  rw [List.getElem?_eq_getElem hi, Option.some.injEq] at hit
  rw [hit, Nat.zero_add] at ok
  constructor
  · rintro a b rfl
    rw [check, Bool.and_eq_true] at ok
    exact high a (List.contains_iff_mem.mp ok.1)
  · have target {dst : Int} (h : available (live pc.toNat) dst = true) : High dst s :=
      fun r mem => high r (List.contains_iff_mem.mp (List.all_eq_true.mp h r mem))
    cases i with
    | basic b =>
      intro r hr
      change r ∈ live (pc+1).toNat at hr
      rw [show (pc+1).toNat = pc.toNat+1 by omega] at hr
      rw [check, Bool.and_eq_true] at ok
      exact kept high r b (List.all_eq_true.mp ok.2 _ hr)
    | jmp d =>
      rw [check, Int.toNat_of_nonneg lo] at ok
      exact target ok
    | bz r d =>
      rw [check, Bool.and_eq_true, Int.toNat_of_nonneg lo] at ok
      simp only [stepI]; split
      · exact target ok.1
      · exact target ok.2

end FormLang.Stage2.SimdGuest.Address
