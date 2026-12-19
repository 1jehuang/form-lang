import FormLang.Machine.BeforeBody

namespace FormLang.Machine.BeforeFrame
open Proc PhysicalFetch BeforeBody

def Clear (f : File) (g : Frame) (s : Stmt) : Prop :=
  ∀ a : Nat, 0x100000 ≤ a → a < (text f).limit →
    let b := UInt64.ofNat a
    match s with
    | .enter n _ => away (g.sp - 8) 8 b ∧
        ∀ i < (args.take n).length, away (g.sp - 8 + disp i) 8 b
    | .call .. => away (g.sp - 8) 8 b
    | _ => Away g b s

variable {t : CPU} {b : Word}

private theorem saves (rs : List Reg) (j : Nat)
    (h : ∀ i, j ≤ i → i < j + rs.length → away (t.f.bp + disp i) 8 b) :
    avoids b none t (save j rs) := by
  induction rs generalizing j t with
  | nil => trivial
  | cons r rs ih =>
    rw [List.length_cons] at h
    refine ⟨h j (Nat.le_refl j) (by omega), ?_⟩
    intro u e
    cases e
    apply ih
    intro i lo hi
    exact h i (by omega) (by omega)

private theorem prep (rs : List Reg) (vs : List Val) (dst : Nat)
    (h : away (t.f.sp - 8) 8 b) : avoids b (some (.call dst)) t (prepare rs vs) := by
  induction rs generalizing vs t with
  | nil => exact h
  | cons r rs ih =>
    cases vs with
    | nil => exact h
    | cons x xs => rw [prepare]; apply readOp; exact ih xs h

theorem before {f : File} {p q : Nat} {s : Stmt} (init : intact f t.f.mem)
    (dec : verify (text f) p s = some q) (no : Clear f t.f s) :
    Before f (safe f) (lower s).cost p t := by
  cases s
  case call dst vs =>
    apply transport init dec
    exact fun a lo hi => prep args vs dst (no a lo hi)
  case enter n k =>
    apply transport init dec
    intro a lo hi
    obtain ⟨push,rest⟩ := no a lo hi
    simp only [lower, List.cons_append, List.nil_append]
    refine ⟨push, ?_⟩
    intro u e
    cases e
    refine ⟨True.intro, ?_⟩
    intro v e
    cases e
    split
    · rw [List.nil_append]
      apply saves
      simpa [Frame.push] using rest
    · rw [List.cons_append, List.nil_append]
      refine ⟨True.intro, ?_⟩
      intro w e
      cases e
      apply saves
      simpa [Frame.push] using rest
  all_goals exact BeforeBody.before init dec no

private theorem above {sp : Word} {a d : Nat} (lo : a + d < sp.toNat) (hd : 8 ≤ d) :
    away (sp - UInt64.ofNat d) 8 (UInt64.ofNat a) := by
  intro i hi eq
  have bound := sp.toNat_lt
  have e := congrArg UInt64.toNat eq
  simp only [UInt64.toNat_add, UInt64.toNat_sub] at e
  change ((2^64 - d % 2^64 + sp.toNat) % 2^64 + i % 2^64) % 2^64 = a % 2^64 at e
  omega

theorem callClear {f : File} {g : Frame} (dst : Nat) (vs : List Val)
    (room : (text f).limit + 8 ≤ g.sp.toNat) : Clear f g (.call dst vs) := by
  intro a _ hi
  exact above (d := 8) (by omega) (by decide)

theorem enterClear {f : File} {g : Frame} (n k : Nat)
    (room : (text f).limit + 8 + 8 * (args.take n).length ≤ g.sp.toNat) :
    Clear f g (.enter n k) := by
  intro a _ hi
  refine ⟨above (d := 8) (by omega) (by decide), ?_⟩
  intro i h
  have e : g.sp - 8 + disp i = g.sp - UInt64.ofNat (8 + 8 * (i+1)) := by
    simp [disp, UInt64.ofNat_add, UInt64.ofNat_mul, UInt64.sub_eq_add_neg,
      UInt64.neg_add, UInt64.add_assoc, UInt64.add_comm]
  rw [e]
  exact above (by omega) (by omega)

end FormLang.Machine.BeforeFrame
