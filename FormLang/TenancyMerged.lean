import FormLang.TenancyDeclass

/-!
# One state, one instruction stream: the seven-component machine merged

`JMSC` is a nest of synchronous products: its state is a nested pair and its operations
are nested subtypes. Here the machine is written directly as **one** design:

* `St7`: a single record with one field per component (kernel/side door, cache sets,
  speculation, BTB, SSB, cores, shared memory with CAS);
* `Ins7`: a single instruction: an issuing tenant plus what it does in each component,
  each part owned by that tenant;
* `M7.step`: updates every field of the record in one step and adds up the costs.

`m7_run` shows the merged machine produces exactly the nested product's log, so
`merged_theorem` (declassified NI with timing included, and cost-completeness at price `0`)
holds of the merged machine. The transfer lemmas (`nid_of_run`, `provides_of_run`) are
generic.

Limit: the record's fields are still disjoint footprints (each component updates only its
own field); interactions between them are not modelled beyond sharing the instruction.
-/

namespace FormLang.Tenancy.Merged

open Compose Joint Machine Link2 JointMachine JointShared Declass
open Link (Res toCost)

variable {R : Type} {Tn : Type} [DecidableEq Tn]

/-! ## Generic transfer along a run equation -/

section Transfer
variable (D D' : Design R Tn) (f : D'.Op → D.Op) (hf : ∀ o, D.owner (f o) = D'.owner o)

include hf in
theorem dpurge_map (pub : D.Op → Bool) (u : Tn) (t : List D'.Op) :
    dpurge D pub u (t.map f) = (dpurge D' (pub ∘ f) u t).map f := by
  simp only [dpurge, List.filter_map]
  congr 1
  apply List.filter_congr
  intro o _
  simp [hf]

include hf in
/-- Declassified NI moves along an owner-preserving run equation. -/
theorem nid_of_run (pub : D.Op → Bool) (s : D.St) (s' : D'.St)
    (hrun : ∀ t, D'.run t s' = D.run (t.map f) s) (h : NID .included D pub s) :
    NID .included D' (pub ∘ f) s' := by
  intro u t
  rw [hrun, hrun, h u, h u ((dpurge D' (pub ∘ f) u t).map f), dpurge_map D D' f hf,
    dpurge_map D D' f hf]
  congr 4
  simp only [dpurge, List.filter_filter]
  apply List.filter_congr
  intro o _
  by_cases h1 : D'.owner o = u <;> simp [h1]

/-- Provision moves along a run equation with a section `g` of `f`. -/
theorem provides_of_run (E : Design R Tn) (g : D.Op → D'.Op) (hg : ∀ o, f (g o) = o)
    (hgo : ∀ o, D'.owner (g o) = D.owner o)
    (s : D.St) (s' : D'.St) (e : E.St) (π : Cost R)
    (hrun : ∀ t, D'.run t s' = D.run (t.map f) s) (h : Provides D E s e π) :
    Provides D' E s' e π := by
  obtain ⟨tr, htr, hv⟩ := h
  refine ⟨g ∘ tr, fun o => by simp [hgo, htr], fun u t => ?_⟩
  rw [hrun, List.map_map]
  have : (f ∘ g ∘ tr) = tr := funext fun o => hg _
  rw [this]; exact hv u t
end Transfer

/-! ## The merged seven-component design -/

section Seven
variable (D1 D2 D3 D4 D5 D6 D7 : Design R Tn)

/-- One record, one field per component. -/
structure St7 where
  c1 : D1.St
  c2 : D2.St
  c3 : D3.St
  c4 : D4.St
  c5 : D5.St
  c6 : D6.St
  c7 : D7.St

/-- One instruction: the issuing tenant and its action in every component. -/
structure Ins7 where
  who : Tn
  o1 : D1.Op
  o2 : D2.Op
  o3 : D3.Op
  o4 : D4.Op
  o5 : D5.Op
  o6 : D6.Op
  o7 : D7.Op
  h1 : D1.owner o1 = who
  h2 : D2.owner o2 = who
  h3 : D3.owner o3 = who
  h4 : D4.owner o4 = who
  h5 : D5.owner o5 = who
  h6 : D6.owner o6 = who
  h7 : D7.owner o7 = who

/-- The merged machine: one step updates the whole record; costs add up. -/
def M7 : Design R Tn where
  Op := Ins7 D1 D2 D3 D4 D5 D6 D7
  St := St7 D1 D2 D3 D4 D5 D6 D7
  owner i := i.who
  step i s :=
    let r1 := D1.step i.o1 s.c1
    let r2 := D2.step i.o2 s.c2
    let r3 := D3.step i.o3 s.c3
    let r4 := D4.step i.o4 s.c4
    let r5 := D5.step i.o5 s.c5
    let r6 := D6.step i.o6 s.c6
    let r7 := D7.step i.o7 s.c7
    (⟨r1.1, r2.1, r3.1, r4.1, r5.1, r6.1, r7.1⟩,
      comb (comb r1.2 (comb r2.2 (comb r3.2 (comb r4.2 (comb r5.2 r6.2))))) r7.2)

/-- The nested product the merged machine is equal to. -/
abbrev P7 : Design R Tn :=
  dprod (dprod D1 (dprod D2 (dprod D3 (dprod D4 (dprod D5 D6))))) D7

def unpack (s : St7 D1 D2 D3 D4 D5 D6 D7) : (P7 D1 D2 D3 D4 D5 D6 D7).St :=
  ((s.c1, s.c2, s.c3, s.c4, s.c5, s.c6), s.c7)

def pack (s : (P7 D1 D2 D3 D4 D5 D6 D7).St) : St7 D1 D2 D3 D4 D5 D6 D7 :=
  ⟨s.1.1, s.1.2.1, s.1.2.2.1, s.1.2.2.2.1, s.1.2.2.2.2.1, s.1.2.2.2.2.2, s.2⟩

def fl (i : Ins7 D1 D2 D3 D4 D5 D6 D7) : (P7 D1 D2 D3 D4 D5 D6 D7).Op :=
  ⟨(⟨(i.o1, ⟨(i.o2, ⟨(i.o3, ⟨(i.o4, ⟨(i.o5, i.o6), by rw [i.h5, i.h6]⟩), by
      show _ = D5.owner i.o5; rw [i.h4, i.h5]⟩), by show _ = D4.owner i.o4; rw [i.h3, i.h4]⟩),
      by show _ = D3.owner i.o3; rw [i.h2, i.h3]⟩), by show _ = D2.owner i.o2; rw [i.h1, i.h2]⟩,
    i.o7), by show D1.owner i.o1 = D7.owner i.o7; rw [i.h1, i.h7]⟩

def unfl (p : (P7 D1 D2 D3 D4 D5 D6 D7).Op) : Ins7 D1 D2 D3 D4 D5 D6 D7 where
  who := D1.owner p.1.1.1.1
  o1 := p.1.1.1.1
  o2 := p.1.1.1.2.1.1
  o3 := p.1.1.1.2.1.2.1.1
  o4 := p.1.1.1.2.1.2.1.2.1.1
  o5 := p.1.1.1.2.1.2.1.2.1.2.1.1
  o6 := p.1.1.1.2.1.2.1.2.1.2.1.2
  o7 := p.1.2
  h1 := rfl
  h2 := p.1.1.2.symm
  h3 := p.1.1.1.2.2.symm.trans p.1.1.2.symm
  h4 := p.1.1.1.2.1.2.2.symm.trans (p.1.1.1.2.2.symm.trans p.1.1.2.symm)
  h5 := p.1.1.1.2.1.2.1.2.2.symm.trans
    (p.1.1.1.2.1.2.2.symm.trans (p.1.1.1.2.2.symm.trans p.1.1.2.symm))
  h6 := p.1.1.1.2.1.2.1.2.1.2.2.symm.trans (p.1.1.1.2.1.2.1.2.2.symm.trans
    (p.1.1.1.2.1.2.2.symm.trans (p.1.1.1.2.2.symm.trans p.1.1.2.symm)))
  h7 := p.2.symm

theorem m7_step (i : Ins7 D1 D2 D3 D4 D5 D6 D7) (s : St7 D1 D2 D3 D4 D5 D6 D7) :
    (M7 D1 D2 D3 D4 D5 D6 D7).step i s =
      (pack D1 D2 D3 D4 D5 D6 D7 ((P7 D1 D2 D3 D4 D5 D6 D7).step (fl D1 D2 D3 D4 D5 D6 D7 i)
        (unpack D1 D2 D3 D4 D5 D6 D7 s)).1,
       ((P7 D1 D2 D3 D4 D5 D6 D7).step (fl D1 D2 D3 D4 D5 D6 D7 i)
        (unpack D1 D2 D3 D4 D5 D6 D7 s)).2) := rfl

theorem unpack_pack (s : (P7 D1 D2 D3 D4 D5 D6 D7).St) :
    unpack D1 D2 D3 D4 D5 D6 D7 (pack D1 D2 D3 D4 D5 D6 D7 s) = s := rfl

/-- **The merged machine's log is the nested product's log.** -/
theorem m7_run : ∀ (t : List (Ins7 D1 D2 D3 D4 D5 D6 D7)) (s : St7 D1 D2 D3 D4 D5 D6 D7),
    (M7 D1 D2 D3 D4 D5 D6 D7).run t s =
      (P7 D1 D2 D3 D4 D5 D6 D7).run (t.map (fl D1 D2 D3 D4 D5 D6 D7)) (unpack D1 D2 D3 D4 D5 D6 D7 s)
  | [], _ => rfl
  | i :: t, s => by
    have ih := m7_run t ((M7 D1 D2 D3 D4 D5 D6 D7).step i s).1
    show (i.who, _) :: _ = (_, _) :: _
    rw [ih, m7_step, unpack_pack]
    congr 1
    exact Prod.ext (i.h1.symm) rfl

theorem fl_owner (i : Ins7 D1 D2 D3 D4 D5 D6 D7) :
    (P7 D1 D2 D3 D4 D5 D6 D7).owner (fl D1 D2 D3 D4 D5 D6 D7 i) = i.who := i.h1

theorem fl_unfl (p : (P7 D1 D2 D3 D4 D5 D6 D7).Op) :
    fl D1 D2 D3 D4 D5 D6 D7 (unfl D1 D2 D3 D4 D5 D6 D7 p) = p := rfl

end Seven

/-! ## The merged kernel -/

section
variable (n : Nat) (own col : Nat → Tn) (K : Tn) (k : Nat → Nat) (P : Nat) (msk : Tn → Nat → Nat)
  (fs cI r sd : Nat) (pin : Tn → Nat) (sh : Nat → Bool) (pte : Nat → Nat)
  (mskS : Tn → Nat → Nat) (pinS : Tn → Nat)

/-- **The whole machine as one design**: one record state, one instruction stream. -/
abbrev MK : Design Res Tn :=
  M7 (DK n own col) (DE n own K k) (DS own P msk) (DB (Tn := Tn) cI r) (DSB (Tn := Tn) sd)
    (DC n own pin) (DShC n own sh pte mskS pinS)

/-- Merged-machine theorem: declassified NI (public: the CAS part of an instruction) with
timing included, and cost-complete relative to the reference at price `0`. -/
theorem merged_theorem (hn : 0 < n) (hcol : ∀ a, own a = col (a % n)) (G : Grounded (VM n) Tn)
    (m : Nat → Nat) (hG : NI .included (G.toDesign (kpc n).out) (vm0 m))
    (hGW : ∀ o, Wq own (G.owner o) (G.code o))
    (hk : ∀ j, j < n → k j % n = j) (hmsk : ∀ u i, own (msk u i) = u) (hfs : 1 ≤ fs)
    (hpin : ∀ v w, pin v = pin w → v = w)
    (sK sE : SetHw.S Tn) (hsK : SetHw.KInv n K k sK) (hsE : SetHw.EInv n k sE) (hm : sK.mem = sE.mem)
    (sS : Spec.S Tn) (sB sB' : SpecV2.Btb.S Tn) (sB2 : SpecV2.Ssb.S Tn) (sC : Conc.S)
    (hsC : Conc.Inv own pin sC)
    (so : Nat → Option Tn)
    (hcolS : ∀ a, sh a = false → so (a % n) = some (own a))
    (hpte : ∀ a, sh a = false → so (pte a % n) = some (own a))
    (hshc : ∀ c, sh c = true → so (c % n) = none) (sh0 : Shared.S Tn) :
    NID .included (MK n own col K k P msk cI r sd pin sh pte mskS pinS) (fun i => i.o7.2.isCas)
      ⟨h0 (c0 (Tn := Tn) m), sK, sS, sB, sB2, sC, sh0⟩ ∧
    CostComplete (MK n own col K k P msk cI r sd pin sh pte mskS pinS)
      (JESC n own K k P fs cI r sd pin sh pte mskS pinS G)
      ⟨h0 (c0 (Tn := Tn) m), sK, sS, sB, sB2, sC, sh0⟩
      ((vm0 m, sE, sS, sB', sB2, sC), fun _ => sh0) := by
  have hj := jmsc_theorem n own col K k P msk fs cI r sd pin sh pte mskS pinS hn hcol G m hG hGW
    hk hmsk hfs hpin sK sE hsK hsE hm sS sB sB' sB2 sC hsC so hcolS hpte hshc sh0
  have hrun := m7_run (DK n own col) (DE n own K k) (DS own P msk) (DB (Tn := Tn) cI r)
    (DSB (Tn := Tn) sd) (DC n own pin) (DShC n own sh pte mskS pinS)
  exact ⟨nid_of_run _ (MK n own col K k P msk cI r sd pin sh pte mskS pinS) _
      (fl_owner _ _ _ _ _ _ _) (fun p => casPub p.1.2) _ ⟨h0 (c0 (Tn := Tn) m), sK, sS, sB, sB2, sC, sh0⟩
      (fun t => hrun t _) hj.1,
    provides_of_run _ (MK n own col K k P msk cI r sd pin sh pte mskS pinS) _ _
      (unfl _ _ _ _ _ _ _) (fl_unfl _ _ _ _ _ _ _) (fun _ => rfl)
      _ ⟨h0 (c0 (Tn := Tn) m), sK, sS, sB, sB2, sC, sh0⟩ _ _ (fun t => hrun t _) hj.2⟩
end

end FormLang.Tenancy.Merged
