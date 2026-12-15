import FormLang.Architecture.ServiceResidentPagesLoad
import FormLang.Hardware.ServiceDma

/-! A checked resident walk reads and marks only its own physical table pages.
Changing the exterior between walks cannot even change which accessed bits
are set. No use of a paired image, a TLB hit or a machine's current CR3. -/
namespace FormLang.Architecture.ServiceResidentDma
open Hardware BootByteWalk ServiceResidentPages
open Sys.KBootPages (Tenant root)
open ServicePilotDenied (TableByte tbase link)

/-- Same physical reservation as `ServicePlatform.reserved`, including holes,
both arena backings and the whole user text page. The upper bound is exclusive.
No contents are prescribed for uninitialized bytes. -/
def reserved (p : Nat) : Prop := 0x100000 ≤ p ∧ p < 0x800000

def Same (m n : Bytes) : Prop := ∀ a, reserved a → m a = n a

variable {b : ByteArray} {m n : Bytes}

theorem protected_table {t : Tenant} {a : Nat} (h : TableByte t a) : reserved a := by
  cases t <;> simp only [TableByte, root, reserved] at * <;> omega

theorem traffic (h : ServiceDma.Traffic reserved n m) : Same m n :=
  ServiceDma.preserved h

theorem read_eq (a k : Nat) (same : ∀ p, a ≤ p → p < a+k → m p = n p) :
    readLE m a k = readLE n a k := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    rw [readLE, readLE, same a (by omega) (by omega),
      ih (a+1) (fun p lo hi => same p (by omega) (by omega))]

private theorem Same.slot (e : Same m n) (t : Tenant) (l i : Nat) (hl : l < 4) (hi : i < 512) :
    word m ((root t + l)*4096 + 8*i) = word n ((root t + l)*4096 + 8*i) := by
  apply read_eq
  intro p lo up
  exact e p (protected_table (t := t) (by unfold TableByte; omega))

private theorem Same.entry (e : Same m n) (t : Tenant) (l v : Nat) :
    word m (tbase t l + 8*X86.idx v l) = word n (tbase t l + 8*X86.idx v l) :=
  e.slot t (3-l) (X86.idx v l) (by omega) (Nat.mod_lt _ (by decide))

theorem Same.ready (e : Same m n) (h : Ready b n) : Ready b m := by
  refine ⟨h.image, ?_⟩
  intro t l hl i hi
  have cell := h.tables t l hl i hi
  rw [view _ _ i hi] at cell ⊢
  rw [e.slot t l i hl hi]
  exact cell

private theorem Same.mark (e : Same m n) (a : Nat) : Same (access m a) (access n a) := by
  intro p hp
  by_cases eq : p = a
  · subst p; simp only [access, BootByteWalk.mark, ite_true, e a hp]
  · simp only [access, BootByteWalk.mark, ite_eq_right eq, e p hp]

/-- Compare the actual leaf (or fault), entry-read count, and *all* reserved
post-bytes. In particular the two RAMs need not agree on any exterior byte. -/
structure WalkEq (x y : Option X86.Leaf × Nat × Bytes) : Prop where
  leaf : x.1 = y.1
  reads : x.2.1 = y.2.1
  post : Same x.2.2 y.2.2

/-- `link` gives the next checked table base for every present non-huge
upper entry. Keep the normalized model in sync with each actual A-byte write. -/
private theorem lower (cert : ServiceResidentPages.check b) (t : Tenant) (v : Nat)
    (l : Nat) (hl : l ≤ 3) (w u x : Bool) {raw : Nat → Nat} (model : Models n raw)
    (tables : BootCacheLive.Tables b raw) (e : Same m n) :
    WalkEq (walkBytes v l (tbase t l) w u x m) (walkBytes v l (tbase t l) w u x n) := by
  induction l generalizing raw m n w u x with
  | zero =>
    rw [walkBytes, walkBytes, e.entry t 0 v]
    split
    · exact ⟨rfl, rfl, e.mark _⟩
    · exact ⟨rfl, rfl, e⟩
  | succ l ih =>
    let f := root t + (3-(l+1))
    let i := X86.idx v (l+1)
    have hi : i < 512 := Nat.mod_lt _ (by decide)
    let cell := word n (tbase t (l+1) + 8*i)
    rw [walkBytes, walkBytes, e.entry t (l+1) v]
    split
    · next present =>
      dsimp only
      split
      · exact ⟨rfl, rfl, e.mark _⟩
      · next descend =>
        have entry : raw (tbase t (l+1) + i) = word n (tbase t (l+1) + 8*i) := model f i hi
        have next := link (pages cert) tables t l i (by omega) hi
          (by rw [entry]; exact present) (by rw [entry]; exact descend)
        rw [entry] at next
        rw [next]
        have rest := ih (by omega) (w && X86.wBit cell) (u && X86.uBit cell) (x || X86.xdBit cell)
          (model.accessed f i hi)
          (BootCacheLive.tables_preserved tables (BootCacheLive.sameMem_upd _ _ _ (X86.Ni.same_setA _)))
          (e.mark _)
        exact ⟨rest.leaf, congrArg Nat.succ rest.reads, rest.post⟩
    · exact ⟨rfl, rfl, e⟩

theorem Same.walk (e : Same m n) (h : Ready b n) (t : Tenant) (v : Nat) :
    WalkEq (walk b m t v) (walk b n t v) := by
  rw [ServiceResidentPages.walk, ServiceResidentPages.walk, cr3 h.image]
  exact lower h.image t v 3 (by decide) true true false (view n) h.tables e

end FormLang.Architecture.ServiceResidentDma
