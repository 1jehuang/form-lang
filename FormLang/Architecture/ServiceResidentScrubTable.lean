import FormLang.Architecture.ServiceResidentScrubAccess

namespace FormLang.Architecture.ServiceResidentWipe.Scrub
open BootByteWalk (Bytes)
open ServiceResidentPages (Ready walk)
open Sys.KBootPages (Tenant)

theorem same_pages {b : ByteArray} {m : Bytes} (h : check b) :
    Ready b (wipe b m) ↔ Ready b m := by
  have frame (a : Nat) (off : ¬ Written a) : wipe b m a = m a := by
    rw [exact h, ite_eq_right off]
  exact ⟨fun live => ready_frame live (fun a off => (frame a off).symm),
    fun live => ready_frame live frame⟩

theorem mapped_prefix {b m ws} (h : check b) (ready : Ready b (wipe b m))
    (part : ∃ xs, (writes b).reverse = xs ++ ws) :
    Ready b (ram m ws) ∧ ∀ a, ¬ Written a → ram m ws a = m a := by
  unfold ram
  rw [chronology part]
  exact ⟨ready_prefix h ((same_pages h).mp ready) ws.length, (prefix_bounds h m ws.length).2⟩

/-- A separate walk query after the projected explicit stores, not a TLB claim. -/
theorem mapped_walk {b m ws} (h : check b) (ready : Ready b (wipe b m))
    (part : ∃ xs, (writes b).reverse = xs ++ ws) (t : Tenant) (a : Nat) (inside : Written a) :
    ∃ L : X86.Leaf, (walk b (ram m ws) t a).1 = some L ∧ L.w ∧ L.u = false ∧
      L.frame + a % 4096 = a := by
  unfold ram
  rw [chronology part]
  exact mapped h ((same_pages h).mp ready) ws.length t a inside

#print axioms same_pages
#print axioms mapped_prefix
#print axioms mapped_walk
end FormLang.Architecture.ServiceResidentWipe.Scrub
