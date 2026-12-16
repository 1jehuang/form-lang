import FormLang.Architecture.ServiceResidentDmaWalk
import FormLang.Architecture.ServiceResidentScrubStep

/-! Sequential resident projection only. The explicit stores miss every
entry read and every accessed-byte update, including on fault paths. -/
namespace FormLang.Architecture.ServiceResidentBus
open Hardware BootByteWalk ServiceResidentPages
open Sys.KBootPages (Tenant root)
open ServicePilotDenied (TableByte tbase link)
open ServiceResidentWipe ServiceResidentWipe.Scrub

/-- Byte-local updates outside the table blocks can be delayed across a
walk, without losing accessed bits written before a fault. -/
structure LocalEdit (f : Bytes → Bytes) : Prop where
  point : ∀ {m n : Bytes} (p : Nat), m p = n p → f m p = f n p
  table : ∀ (m : Bytes) {t p}, TableByte t p → f m p = m p

variable {f : Bytes → Bytes}

private theorem slot (edit : LocalEdit f) (m : Bytes) (t : Tenant) (v l : Nat) :
    let a := tbase t l + 8 * X86.idx v l
    word (f m) a = word m a ∧ access (f m) a = f (access m a) := by
  let a := tbase t l + 8 * X86.idx v l
  have keep (p : Nat) (lo : a ≤ p) (hi : p < a + 8) : TableByte t p := by
    have idx : X86.idx v l < 512 := Nat.mod_lt _ (by decide)
    unfold a tbase at lo hi
    unfold TableByte
    omega
  constructor
  · apply ServiceResidentDma.read_eq
    exact fun p lo hi => edit.table _ (keep p lo hi)
  · change access (f m) a = f (access m a)
    funext p
    by_cases eq : p = a
    · subst p
      have ht := keep a (Nat.le_refl _) (by omega)
      rw [edit.table _ ht]
      simp only [access, BootByteWalk.mark, ite_true, edit.table m ht]
    · have unchanged (n : Bytes) : access n a p = n p := by
        simp only [access, BootByteWalk.mark, ite_eq_right eq]
      exact (unchanged _).trans (edit.point _ (unchanged m).symm)

private theorem lower {b : ByteArray} {m : Bytes} (cert : ServiceResidentPages.check b)
    (edit : LocalEdit f) (t : Tenant) (v l : Nat)
    (hl : l ≤ 3) (w u x : Bool) {raw : Nat → Nat} (model : Models m raw)
    (tables : BootCacheLive.Tables b raw) :
    (walkBytes v l (tbase t l) w u x (f m)).2.2 =
      f (walkBytes v l (tbase t l) w u x m).2.2 := by
  induction l generalizing raw m w u x with
  | zero =>
    obtain ⟨read, markEq⟩ := slot edit m t v 0
    rw [walkBytes, walkBytes, read]
    split
    · exact markEq
    · rfl
  | succ l ih =>
    let page := root t + (3-(l+1))
    let i := X86.idx v (l+1)
    have hi : i < 512 := Nat.mod_lt _ (by decide)
    obtain ⟨read, markEq⟩ := slot edit m t v (l+1)
    rw [walkBytes, walkBytes, read]
    split
    · next present =>
      dsimp only
      rw [markEq]
      split
      · rfl
      · next descend =>
        have entry : raw (tbase t (l+1) + i) = word m (tbase t (l+1) + 8*i) := model page i hi
        have next := link (pages cert) tables t l i (by omega) hi
          (by rw [entry]; exact present) (by rw [entry]; exact descend)
        rw [entry] at next
        rw [next]
        exact ih (by omega) _ _ _ (model.accessed page i hi)
          (BootCacheLive.tables_preserved tables (BootCacheLive.sameMem_upd _ _ _ (X86.Ni.same_setA _)))
    · rfl

theorem LocalEdit.walk {b m} (edit : LocalEdit f) (h : ServiceResidentPages.Ready b m)
    (t : Tenant) (v : Nat) : advance b (f m) (t,v) = f (advance b m (t,v)) := by
  have base : Sys.KBootPages.jobCR3 b t = tbase t 3 := cr3 h.image t
  simp only [ServiceResidentPages.advance, ServiceResidentPages.walk, base]
  exact lower (m := m) h.image edit t v 3 (by decide) true true false (view m) h.tables

theorem walk {b m} {ws : List Nat} (h : ServiceResidentPages.Ready b m)
    (covered : ∀ a, Covers ws.reverse a → Written a) (t : Sys.KBootPages.Tenant) (v : Nat) :
    ServiceResidentPages.advance b (ram m ws) (t,v) =
      ram (ServiceResidentPages.advance b m (t,v)) ws := by
  have edit : LocalEdit (fun n => ram n ws) := by
    constructor
    · intro m n p eq
      simp only [ram,erase_exact,eq]
    · intro m t p bound
      have keep : ¬ Covers ws.reverse p := by
        intro hp
        have wr := covered p hp
        cases t <;> simp only [TableByte, root, Written, Scanned] at bound wr <;> omega
      rw [ram, erase_exact, ite_eq_right keep]
  exact edit.walk h t v

#print axioms LocalEdit.walk
#print axioms walk
end FormLang.Architecture.ServiceResidentBus
