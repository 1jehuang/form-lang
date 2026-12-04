import FormLang.TenancyLink2Color
import FormLang.TenancySetEvict
import FormLang.TenancySpecMit
import FormLang.TenancySpecV2
import FormLang.TenancyConc

/-!
# Capstone: the chosen kernel design, all channels, one statement

Chosen design (all parameters are arguments of `capstone`):
* LLC/cache sets: page coloring `col` (`own a = col (a % n)`), whole kernel linked to
  hardware by `colored_end_to_end` (Linux tier + side-door programs + snapshots +
  fork + share; restore excluded).
* TLB/eviction alternative: kernel-PCID eviction `kevict_ni` (kernel lines `k`, PCID `K`).
* Spectre v1: index masking `msk` into the caller's region (`mask_ni`).
* Spectre v2: per-tenant tagged BTB (`tagged_ni`).
* Spectre v4: per-tenant scratch buffer (`perbuf_ni`).
* Cores: injective pinning `pin`, coloring, TDMA bus, no shared lines (`tdma_ni`).

**Honest scope.** This is a conjunction of noninterference results for separate
channel models that share the tenant type and ownership map. It is *not* a single
composed machine in which all channels interact. Each conjunct is proved against its
own hardware model. Composition across channels is argued (each model abstracts away
the others' state), not proved. See `docs/THEOREM.md`.
-/

namespace FormLang.Tenancy.Capstone

open Link2 in
theorem capstone {Tn : Type} [DecidableEq Tn]
    -- shared parameters
    (n : Nat) (hn : 0 < n) (own : Nat → Tn) (col : Nat → Tn) (hcol : ∀ a, own a = col (a % n))
    -- whole-kernel refinement (colored)
    (G : Grounded (VM n) Tn) (m : Nat → Nat) (hG : NI .included (G.toDesign (kpc n).out) (vm0 m))
    -- kernel-PCID eviction
    (K : Tn) (k : Nat → Nat) (hk : ∀ j, j < n → k j % n = j)
    -- Spectre v1 masking
    (P : Nat) (msk : Tn → Nat → Nat) (hmsk : ∀ u i, own (msk u i) = u)
    -- Spectre v2/v4 stall parameters (irrelevant to the chosen mitigations)
    (cI r sd : Nat)
    -- cores
    (pin : Tn → Nat) (hpin : ∀ v w, pin v = pin w → v = w) :
    -- (1) whole kernel on colored hardware
    ((∀ u t, WFC n own t → hobsC n own col u t (h0 (c0 (Tn := Tn) m)) =
        view u (((kpc n).Kernel Tn).run t ((kpc n).init (vm0 m)))) ∧
      NI .included ((kpc n).Kernel Tn) ((kpc n).init (vm0 m)) ∧
      CostComplete ((kpc n).Kernel Tn) (G.toDesign (kpc n).out) ((kpc n).init (vm0 m)) (vm0 m)) ∧
    -- (2) kernel-PCID eviction, no flush
    (∀ u t s, SetHw.KWF n own K k t → SetHw.KInv n K k s →
      SetHw.obsK n own K (SetHw.loads k n) u t s = SetHw.obsK n own K (SetHw.loads k n) u (SetHw.purge u t) s) ∧
    -- (3) Spectre v1
    Spec.MNI own P (Spec.maskM msk) ∧
    -- (4) Spectre v2
    SpecV2.Btb.NI (Tn := Tn) cI r .tagged ∧
    -- (5) Spectre v4
    SpecV2.Ssb.NI (Tn := Tn) sd .perbuf ∧
    -- (6) true concurrency
    Conc.NI n own pin (fun _ => false) true :=
  ⟨colored_end_to_end n hcol G m hG,
   fun u t s hw hs => SetHw.kevict_ni n own K k hn hk u t hw s hs,
   Spec.mask_ni own P msk hmsk,
   SpecV2.Btb.tagged_ni cI r,
   SpecV2.Ssb.perbuf_ni sd,
   Conc.tdma_ni n own pin (fun _ => false) hpin (fun _ => rfl) col hcol⟩

end FormLang.Tenancy.Capstone
