import FormLang.TenancySetEvict
import FormLang.TenancySpecMit
import FormLang.TenancySpecV2

/-!
# Per-channel design choices against the merged cost (Pareto statement)

For every channel, the mitigation chosen in `capstone` costs no more than each
proved-secure alternative, under the stated parameter conditions, and strictly less
under the strict conditions. Because each channel's price is additive and
independent, a componentwise-minimal choice per channel minimizes the merged cost.
* v1: masking (+1) vs fence (+`fs`): `≤` iff `1 ≤ fs`, `<` iff `1 < fs`.
* v2: tagged BTB (≤ 1) vs IBPB (`cI + 1`) and retpoline (`r`, needs `1 ≤ r`).
* v4: per-tenant buffer (1) vs SSBD (`1 + sd`): `<` iff `0 < sd`.
* TLB: kernel-PCID eviction vs `epre`: one fewer instruction, `n - 1` fewer TLB misses,
  no flush, same cache misses.
-/

namespace FormLang.Tenancy.Pareto

open SetHw in
theorem pareto {Tn : Type} [DecidableEq Tn] (own : Nat → Tn)
    (P fs cI r sd : Nat) (hr : 1 ≤ r)
    (n : Nat) (hn : 0 < n) (K : Tn) (k : Nat → Nat) (hk : ∀ j, j < n → k j % n = j)
    (u : Tn) (huK : u ≠ K) (o : Op) (ho : own o.addr = u) (hko : k (o.addr % n) ≠ o.addr)
    (s1 s2 : S Tn) (h1 : KInv n K k s1) (h2 : EInv n k s2) :
    -- v1
    (∀ (i : Nat) (s : Spec.S Tn),
      ((Spec.mstep own P (Spec.maskM (fun _ _ => 0)) u (.call i) s).2.2 <
        (Spec.mstep own P (Spec.fenceM fs) u (.call i) s).2.2 ↔ 1 < fs)) ∧
    -- v2
    (∀ (t : Nat) (s s' s'' : SpecV2.Btb.S Tn),
      (SpecV2.Btb.step cI r .tagged u t s).2 ≤ (SpecV2.Btb.step cI r .ibpb u t s').2 ∧
      (SpecV2.Btb.step cI r .tagged u t s).2 ≤ (SpecV2.Btb.step cI r .retpoline u t s'').2) ∧
    -- v4
    (∀ (v : Nat) (s s' : SpecV2.Ssb.S Tn),
      (SpecV2.Ssb.step sd .perbuf u (.call v) s).2 ≤ (SpecV2.Ssb.step sd .ssbd u (.call v) s').2 ∧
      ((SpecV2.Ssb.step sd .perbuf u (.call v) s).2 < (SpecV2.Ssb.step sd .ssbd u (.call v) s').2 ↔ 0 < sd)) ∧
    -- TLB/eviction
    (let a := (stepK n own K (loads k n) u o s1).2.2
     let b := (step n own (epre n k) u o s2).2.2
     a.instr + 1 = b.instr ∧ a.cmiss = b.cmiss ∧ a.tmiss + (n - 1) = b.tmiss ∧ a.flush = 0 ∧ b.flush = 1) := by
  refine ⟨fun i s => Spec.mask_cheaper own P fs u i s,
    fun t s s' s'' => SpecV2.Btb.btb_cheapest cI r hr u t s s' s'',
    fun v s s' => ?_, ?_⟩
  · rw [SpecV2.Ssb.perbuf_cost, SpecV2.Ssb.ssbd_cost]; omega
  · have a := (kstep n own K k hn hk u o s1 h1 huK ho hko).2.1
    have b := (estep n (own := own) k hn hk u o s2 h2 ho hko).2.1
    simp only [a, b]; exact ⟨trivial, trivial, by omega, trivial, trivial⟩

end FormLang.Tenancy.Pareto
