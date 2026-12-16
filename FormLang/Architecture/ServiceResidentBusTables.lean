import FormLang.Architecture.ServiceResidentDmaWalk
import FormLang.Architecture.ServiceResidentScrubStep

/-! Sequential resident projection only. The explicit stores miss every
entry read and every accessed-byte update, including on fault paths. -/
namespace FormLang.Architecture.ServiceResidentBus
open Hardware BootByteWalk ServiceResidentPages
open Sys.KBootPages (Tenant root)
open ServicePilotDenied (TableByte tbase link)
open ServiceResidentWipe ServiceResidentWipe.Scrub

variable {ws : List Nat}

private theorem slot (covered : ∀ a, Covers ws.reverse a → Written a)
    (m : Bytes) (t : Tenant) (v l : Nat) :
    let a := tbase t l + 8 * X86.idx v l
    word (ram m ws) a = word m a ∧ access (ram m ws) a = ram (access m a) ws := by
  let a := tbase t l + 8 * X86.idx v l
  have keep (p : Nat) (lo : a ≤ p) (hi : p < a + 8) : ¬ Covers ws.reverse p := by
    have bound : TableByte t p := by
      have idx : X86.idx v l < 512 := Nat.mod_lt _ (by decide)
      unfold a tbase at lo hi
      unfold TableByte
      omega
    intro hp
    have wr := covered p hp
    cases t <;> simp only [TableByte, root, Written, Scanned] at bound wr <;> omega
  constructor
  · apply ServiceResidentDma.read_eq
    intro p lo hi
    rw [ram, erase_exact, ite_eq_right (keep p lo hi)]
  · change access (ram m ws) a = ram (access m a) ws
    funext p
    by_cases eq : p = a
    · subst p
      simp only [access, BootByteWalk.mark, ram, erase_exact, ite_true,
        ite_eq_right (keep a (Nat.le_refl _) (by omega))]
    · simp only [access, BootByteWalk.mark, ram, erase_exact, ite_eq_right eq]

private theorem lower {b : ByteArray} {m : Bytes} (cert : ServiceResidentPages.check b)
    (covered : ∀ a, Covers ws.reverse a → Written a) (t : Tenant) (v l : Nat)
    (hl : l ≤ 3) (w u x : Bool) {raw : Nat → Nat} (model : Models m raw)
    (tables : BootCacheLive.Tables b raw) :
    (walkBytes v l (tbase t l) w u x (ram m ws)).2.2 =
      ram (walkBytes v l (tbase t l) w u x m).2.2 ws := by
  induction l generalizing raw m w u x with
  | zero =>
    obtain ⟨read, markEq⟩ := slot covered m t v 0
    rw [walkBytes, walkBytes, read]
    split
    · exact markEq
    · rfl
  | succ l ih =>
    let f := root t + (3-(l+1))
    let i := X86.idx v (l+1)
    have hi : i < 512 := Nat.mod_lt _ (by decide)
    obtain ⟨read, markEq⟩ := slot covered m t v (l+1)
    rw [walkBytes, walkBytes, read]
    split
    · next present =>
      dsimp only
      rw [markEq]
      split
      · rfl
      · next descend =>
        have entry : raw (tbase t (l+1) + i) = word m (tbase t (l+1) + 8*i) := model f i hi
        have next := link (pages cert) tables t l i (by omega) hi
          (by rw [entry]; exact present) (by rw [entry]; exact descend)
        rw [entry] at next
        rw [next]
        exact ih (by omega) _ _ _ (model.accessed f i hi)
          (BootCacheLive.tables_preserved tables (BootCacheLive.sameMem_upd _ _ _ (X86.Ni.same_setA _)))
    · rfl

theorem walk {b m} {ws : List Nat} (h : ServiceResidentPages.Ready b m)
    (covered : ∀ a, Covers ws.reverse a → Written a) (t : Sys.KBootPages.Tenant) (v : Nat) :
    ServiceResidentPages.advance b (ram m ws) (t,v) =
      ram (ServiceResidentPages.advance b m (t,v)) ws := by
  have base : Sys.KBootPages.jobCR3 b t = tbase t 3 := cr3 h.image t
  simp only [ServiceResidentPages.advance, ServiceResidentPages.walk, base]
  exact lower (m := m) (ws := ws) h.image covered t v 3 (by decide) true true false (view m) h.tables

end FormLang.Architecture.ServiceResidentBus
