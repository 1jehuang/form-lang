import FormLang.TenancyLinkX86

/-!
# `restore` as a concrete x86 instruction sequence

`Link.rmix` restores a tenant's partition as a model operation, including its TLB and
paging-structure-cache slices and its data-cache sets, which real x86 cannot load.
Here the kernel's restore is an actual `Insn` program run on the x86 model:

```
mov r0, PCID(u); invpcid 1, r0, r0          -- drop u's TLB and PSC slices
for a in L: mov r2, KBASE + a; mov r3, sn.mem a; st [r2], r3   -- direct-map copy
```

* `rseq_spec`: running it from `cur` yields exactly `rmixF u cur sn` (up to the scratch
  registers): `u`'s memory from the snapshot, `u`'s TLB/PSC slices empty, every other
  field (other tenants' slices, data cache, CR3, ...) untouched. `L` must list exactly
  `u`'s addresses (`hL`).
  The kernel runs it in supervisor mode (`cur.cpl ≠ 3`): the direct map is
  supervisor-only.
* `rseq_cost`: its cost depends only on `L` (public layout), not on `cur` or `sn`.
* `rmixF_inv`, `rmixF_other`, `rmixF_own`: the isolation invariant holds afterwards; other
  tenants' views are unchanged (as for `rmix`); `u`'s view afterwards depends only on the
  snapshot and `u`'s view before.
* `rmixF_rmix`: `rmixF` and `rmix` agree on memory and on every other tenant; they
  differ only in `u`'s microarchitectural slices (empty TLB/PSC instead of the snapshot's,
  current data-cache sets instead of the snapshot's).

Limit: `x86_refines_kernel` is still stated for `rmix`; with the concrete sequence `u`
pays later TLB/cache refills that the kernel spec's restore does not charge, so the exact
cost equality becomes the isolation facts above, not an equality with the spec.
-/

namespace FormLang.X86.Restore
open FormLang FormLang.X86 FormLang.X86.Ni FormLang.X86.Link

variable {Tn : Type} [DecidableEq Tn] (C : Cfg Tn)

/-- Run a straight-line instruction sequence, adding costs. -/
def runI : List Insn → MSt → MSt × Cost Res
  | [], s => (s, 0)
  | i :: t, s => ((runI t (step i s).1).1, (step i s).2 + (runI t (step i s).1).2)

theorem runI_append (a b : List Insn) (s : MSt) :
    runI (a ++ b) s = ((runI b (runI a s).1).1, (runI a s).2 + (runI b (runI a s).1).2) := by
  induction a generalizing s with
  | nil => simp only [List.nil_append, runI]; rw [Cost.zero_add]
  | cons i a ih => simp only [List.cons_append, runI, ih]; rw [Cost.add_assoc]

/-- Copy one word into physical address `a` through the kernel direct map. -/
def cp1 (a v : Nat) : List Insn := [.mov 2 (KBASE + a), .mov 3 v, .st 2 3]

def cpAll (sn : MSt) : List Nat → List Insn
  | [] => []
  | a :: L => cp1 a (sn.mem a) ++ cpAll sn L

/-- The concrete restore sequence. -/
def rseq (u : Tn) (sn : MSt) (L : List Nat) : List Insn :=
  [.mov 0 (P C u), .invpcid 1 0 0] ++ cpAll sn L

/-- The restore it implements: `u`'s memory from the snapshot, `u`'s TLB and PSC slices
flushed. -/
def rmixF (u : Tn) (cur sn : MSt) : MSt :=
  { cur with mem := fun a => if C.own a = u then sn.mem a else cur.mem a, tlb := invPcid cur.tlb (P C u), psc := pscInv cur.psc (P C u) }

def c1cost (a : Nat) : Cost Res :=
  cv 1 0 0 0 0 0 0 0 + (cv 1 0 0 0 0 0 0 0 + (cv 1 1 0 (if PT ≤ a then 1 else 0) 0 0 0 0 + cd 0 + 0))

/-- Premise `s.cpl ≠ 3`: the direct-map store is supervisor-only. -/
theorem cp1_run (a v : Nat) (s : MSt) (hc : s.cpl ≠ 3) :
    runI (cp1 a v) s = ({ s with reg := upd (upd s.reg 2 (KBASE + a)) 3 v, mem := upd s.mem a v },
      c1cost a) := by
  have hk : KBASE ≤ KBASE + a := Nat.le_add_right _ _
  have hs : KBASE + a - KBASE = a := by omega
  simp only [cp1, runI, step, xlate, upd, hk, if_true, hs, hc, if_false, fillPsc, dcAcc, dcMiss, c1cost]
  simp

def lcost : List Nat → Cost Res
  | [] => 0
  | a :: L => c1cost a + lcost L

theorem cpAll_run (sn : MSt) : ∀ (L : List Nat) (s : MSt), s.cpl ≠ 3 → ∃ r,
    runI (cpAll sn L) s = ({ s with reg := r, mem := fun x => if x ∈ L then sn.mem x else s.mem x },
      lcost L)
  | [], s, _ => ⟨s.reg, by simp [cpAll, runI, lcost]⟩
  | a :: L, s, hc => by
    obtain ⟨r, hr⟩ := cpAll_run sn L
      { s with reg := upd (upd s.reg 2 (KBASE + a)) 3 (sn.mem a), mem := upd s.mem a (sn.mem a) } hc
    refine ⟨r, ?_⟩
    rw [cpAll, runI_append, cp1_run _ _ _ hc, hr]
    simp only [lcost, Prod.mk.injEq, and_true]
    congr 1
    funext x
    by_cases h : x ∈ L
    · simp [h]
    · by_cases hx : x = a
      · subst hx; simp [upd]
      · simp [h, hx, upd]

variable (L : List Nat)

/-- Cost of the restore: depends only on the address list. -/
def rcost (L : List Nat) : Cost Res := cv 1 0 0 0 0 0 0 0 + (cv 1 0 0 0 1 0 0 0 + lcost L)

/-- **The restore sequence implements `rmixF`** (scratch registers aside), at cost
`rcost L`. Premise `cur.cpl ≠ 3`: kernel code, supervisor-only direct map. -/
theorem rseq_spec (u : Tn) (cur sn : MSt) (hc : cur.cpl ≠ 3) (hL : ∀ a, a ∈ L ↔ C.own a = u) :
    ∃ r, runI (rseq C u sn L) cur = ({ rmixF C u cur sn with reg := r }, rcost L) := by
  have hp : P C u % 4096 = P C u := Nat.mod_eq_of_lt (P_lt C u)
  obtain ⟨r, hr⟩ := cpAll_run sn L
    { cur with reg := upd cur.reg 0 (P C u), tlb := invPcid cur.tlb (P C u), psc := pscInv cur.psc (P C u) } hc
  refine ⟨r, ?_⟩
  rw [rseq, runI_append]
  simp only [runI, step, upd, if_true, hp, Nat.one_ne_zero, Nat.le_refl, if_false]
  simp only [upd] at hr
  rw [hr]
  simp only [rmixF, rcost, Prod.mk.injEq]
  refine ⟨?_, ?_⟩
  · congr 1
    funext x
    by_cases h : C.own x = u
    · simp [h, (hL x).2 h]
    · have : x ∉ L := fun hx => h ((hL x).1 hx)
      simp [h, this]
  · exact Cost.ext (funext fun _ => by simp [Cost.add_get]; omega)

/-- **Timing of the restore is public**: the same for every supervisor-mode current
state (`cpl ≠ 3`, as the direct map is supervisor-only) and snapshot. -/
theorem rseq_cost (u : Tn) (cur sn cur' sn' : MSt) (hc : cur.cpl ≠ 3) (hc' : cur'.cpl ≠ 3)
    (hL : ∀ a, a ∈ L ↔ C.own a = u) :
    (runI (rseq C u sn L) cur).2 = (runI (rseq C u sn' L) cur').2 := by
  obtain ⟨_, h1⟩ := rseq_spec C L u cur sn hc hL
  obtain ⟨_, h2⟩ := rseq_spec C L u cur' sn' hc' hL
  rw [h1, h2]

theorem rmixF_inv (u : Tn) {cur sn : MSt} (h1 : Inv C cur) (h2 : Inv C sn) :
    Inv C (rmixF C u cur sn) := by
  refine ⟨fun a ha => ?_, fun x => ?_, fun w x e he => ?_, fun w k key r hr => ?_⟩
  · simp only [rmixF]; split
    · exact h2.1 a ha
    · exact h1.1 a ha
  · simp only [rmixF, invPcid]; split
    · rfl
    · exact h1.2.1 x
  · simp only [rmixF, invPcid] at he; split at he
    · cases he
    · exact h1.2.2.1 w x e he
  · simp only [rmixF, pscInv] at hr; split at hr
    · cases hr
    · exact h1.2.2.2 w k key r hr

/-- Other tenants' views are unchanged by `u`'s restore. -/
theorem rmixF_other (u v : Tn) (hv : v ≠ u) (cur sn : MSt) : Lo C u (rmixF C v cur sn) cur := by
  have hq : P C u ≠ P C v := fun h => hv (C.pcid_inj u v h).symm
  refine ⟨fun a ha => ?_, ?_, ?_, fun a _ => rfl⟩
  · have : C.own a ≠ v := by rw [ha]; exact Ne.symm hv
    simp only [rmixF, this, if_false]
  · funext x; simp only [rmixF, invPcid, hq, if_false]
  · funext k key; simp only [rmixF, pscInv, hq, if_false]

/-- `u`'s view after the restore depends only on the snapshot and its view before. -/
theorem rmixF_own (u : Tn) {cur1 cur2 sn1 sn2 : MSt} (hc : Lo C u cur1 cur2)
    (hs : Agree C.own u sn1.mem sn2.mem) : Lo C u (rmixF C u cur1 sn1) (rmixF C u cur2 sn2) := by
  refine ⟨fun a ha => ?_, ?_, ?_, fun a ha => hc.2.2.2 a ha⟩
  · simp only [rmixF, ha, if_true]; exact hs a ha
  · funext x; simp [rmixF, invPcid]
  · funext k key; simp [rmixF, pscInv]

/-- `rmixF` against the model `rmix`: same memory, same for every other tenant. -/
theorem rmixF_rmix (u : Tn) (cur sn : MSt) :
    (rmixF C u cur sn).mem = (rmix C u cur sn).mem ∧
    (∀ v, v ≠ u → (rmixF C u cur sn).tlb (P C v) = (rmix C u cur sn).tlb (P C v) ∧
      (rmixF C u cur sn).psc (P C v) = (rmix C u cur sn).psc (P C v) ∧
      ∀ a, C.own a = v → (rmixF C u cur sn).dc (cset a) = (rmix C u cur sn).dc (cset a)) := by
  refine ⟨rfl, fun v hv => ?_⟩
  have hq : P C v ≠ P C u := fun h => hv (C.pcid_inj v u h)
  refine ⟨?_, ?_, fun a ha => ?_⟩
  · funext x; simp [rmixF, rmix, invPcid, hq]
  · funext k key; simp [rmixF, rmix, pscInv, hq]
  · have ho : C.own (8 * cset a) ≠ u := by
      rw [C.colored _ _ (cset_rep (cset_lt a)), ha]; exact hv
    simp [rmixF, rmix, ho]

end FormLang.X86.Restore
