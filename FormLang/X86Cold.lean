import FormLang.X86RestoreHw

/-!
# A kernel spec whose restore leaves caches cold (item 12)

`Tenancy.KParams.Kernel` restores the whole snapshot (TLB slices included) at the
constant price `cSnap`; the real x86 restore `rseq` cannot do that. Without changing
`Tenancy.lean`, `kstepR` is the same kernel except that `restore u k` applies a given
restore function `rf u cur sn` and charges the per-tenant public price `π + pr u`.

Generic results (any machine, any `rf`, `pr`):

* `coldR_ni`: the revised kernel is noninterfering (it is still a local design).
* `coldR_cost_complete`: it still provides every timing-noninterfering design on the
  machine at price `π` (provision uses only side-door operations, which are unchanged).

x86 instance: `rf u cur sn = rmixF u cur sn` with the snapshot's registers (memory from
the snapshot, `u`'s TLB/PSC slices flushed, data cache as it is), `pr u = rcost (Ls u)`.

* `x86F_refines_cold`: the hardware kernel with the real restore program (`hstepF`)
  implements the revised spec exactly: results and full x86 costs, including the restore
  price and all later TLB/PSC refills.
* `x86F_end_to_end`: refinement, NI with timing, and cost-completeness at `swc`, for
  the concrete restore. This removes the "model restore" assumption of
  `x86_end_to_end` for the TLB/PSC.

Assumed, not proved: `Ls u` lists exactly `u`'s addresses. The STLB model
(`X86StlbLink`) still uses the model restore of its STLB slice.
-/

namespace FormLang.Tenancy.Cold
open FormLang FormLang.Tenancy

variable {R Tn : Type} [DecidableEq Tn] {M : Iface R} (K : KParams R M)
  (rf : Tn → M.St → M.St → M.St) (pr : Tn → Cost R)

def kstepR : K.Op Tn → Part M.St → Part M.St × Nat × Cost R
  | .restore u k, p => match p.snaps k with
    | some (v, _) => ({ p with vm := rf u p.vm v, seed := p.seed + 1 }, 1, K.π + pr u)
    | none => (p, 0, K.π + 0)
  | o, p => K.kstep o p

abbrev locR : Local R Tn := ⟨K.Op Tn, Part M.St, K.owner, kstepR K rf pr⟩

abbrev KernelR : Design R Tn := (locR K rf pr).toDesign

theorem kstepR_ne (o : K.Op Tn) (p : Part M.St) (ho : ∀ u k, o ≠ .restore u k) :
    kstepR K rf pr o p = K.kstep o p := by
  cases o with
  | restore u k => exact absurd rfl (ho u k)
  | _ => rfl

theorem coldR_ni (tp : Timing) (k0 : Tn → Part M.St) : NI tp (KernelR K rf pr) k0 :=
  (locR K rf pr).local_ni tp k0

theorem lrun_side (G : Grounded M Tn) (u : Tn) : ∀ (t : List G.Op) (p : Part M.St),
    (locR K rf pr).lrun u (t.map (K.tr G)) p = (K.loc Tn).lrun u (t.map (K.tr G)) p
  | [], _ => rfl
  | o :: t, p => by
    simp only [List.map_cons, Local.lrun]
    have e : kstepR K rf pr (K.tr G o) p = K.kstep (K.tr G o) p := rfl
    split
    · rw [e, lrun_side G u t]
    · rw [lrun_side G u t]

/-- **The cold-restore kernel is still secure and cost-complete at `π`.** -/
theorem coldR_cost_complete (tp : Timing) (G : Grounded M Tn) (s0 : M.St)
    (hG : NI .included (G.toDesign K.out) s0) :
    NI tp (KernelR K rf pr) (K.init s0) ∧
      Provides (KernelR K rf pr) (G.toDesign K.out) (K.init s0) s0 K.π := by
  refine ⟨coldR_ni K rf pr tp _, K.tr G, fun _ => rfl, fun u t => ?_⟩
  rw [(locR K rf pr).local_view_eq, lrun_side, ← (K.loc Tn).local_view_eq,
    K.universal_included G s0 hG u t]
  exact KParams.lrel_of_eq _

end FormLang.Tenancy.Cold

namespace FormLang.X86.Cold
open FormLang FormLang.Tenancy FormLang.Tenancy.Cold FormLang.X86 FormLang.X86.Ni
  FormLang.X86.Link FormLang.X86.Restore FormLang.X86.RestoreHw

variable {Tn : Type} [DecidableEq Tn] (C : Cfg Tn) (Ls : Tn → List Nat)

/-- The spec's restore: the real restore's effect, with the snapshot's registers. -/
def rfX (u : Tn) (cur sn : MSt) : MSt := { rmixF C u cur sn with reg := sn.reg }

abbrev KC := KernelR (kp C) (rfX C) (fun u => rcost (Ls u))

variable (hLs : ∀ u a, a ∈ Ls u ↔ C.own a = u)
include hLs

theorem stepC_own (o : (kp C).Op Tn) (u : Tn) (sm ac : Bool) (hu : (kp C).owner o = u)
    (ho : OkOp C o) (h : HS Tn) (p : Part MSt) (hb : Bd C u sm ac h p) :
    (hstepF C Ls o h).2 = (kstepR (kp C) (rfX C) (fun u => rcost (Ls u)) o p).2 ∧
      Bd C u sm ac (hstepF C Ls o h).1 (kstepR (kp C) (rfX C) (fun u => rcost (Ls u)) o p).1 := by
  cases o with
  | restore v k =>
    have hu : v = u := hu; subst hu
    have hs := hb.2.2.2.2.2.2 k
    simp only [hstepF, kstepR]
    cases hh : h.snaps v k with
    | none =>
      cases e : p.snaps k with
      | none => exact ⟨rfl, hb⟩
      | some _ => rw [hh, e] at hs; exact False.elim hs
    | some sn =>
      cases e : p.snaps k with
      | none => rw [hh, e] at hs; exact False.elim hs
      | some y =>
        obtain ⟨w, sd⟩ := y
        rw [hh, e] at hs
        obtain ⟨s1, s2, s3, s4, s5, s6⟩ := hs
        obtain ⟨r, f⟩ := rseq_spec C (Ls v) v h.m sn (hLs v)
        simp only [f]
        exact ⟨rfl, ⟨rmixF_inv C v hb.1.1 s1, hb.1.2.1, hb.1.2.2.1, hb.1.2.2.2⟩,
          rmixF_inv C v hb.2.1 s2, rmixF_own C v hb.2.2.1 s3.1,
          by simp only [tupd, if_true, rfX]; exact s4, hb.2.2.2.2.1, hb.2.2.2.2.2.1,
          hb.2.2.2.2.2.2⟩
  | _ =>
    rw [hstepF_ne C Ls _ h (by intro _ _ h; cases h),
      kstepR_ne (kp C) (rfX C) _ _ p (by intro _ _ h; cases h)]
    exact step_own C _ u sm ac hu ho h p hb

theorem stepC_other (o : (kp C).Op Tn) (u : Tn) (sm ac : Bool) (hu : (kp C).owner o ≠ u)
    (ho : OkOp C o) (h : HS Tn) (p : Part MSt) (hb : Bd C u sm ac h p) :
    Bd C u sm ac (hstepF C Ls o h).1 p := by
  cases o with
  | restore v k =>
    obtain ⟨g, l, r, s⟩ := stepF_other C Ls hLs (.restore v k) u sm ac hu ho h hb.1
    obtain ⟨-, hIv, hL, hr, vsm, vac, hS⟩ := hb
    exact ⟨g, hIv, Lo.trans C l hL, r.trans hr, vsm, vac, fun j => by rw [s]; exact hS j⟩
  | _ =>
    rw [hstepF_ne C Ls _ h (by intro _ _ h; cases h)]
    exact step_other C _ u sm ac hu ho h p hb

theorem linkC (u : Tn) (sm ac : Bool) : ∀ (t : List ((kp C).Op Tn)) (h : HS Tn) (p : Part MSt),
    WF C t → Bd C u sm ac h p →
      hobsF C Ls u t h = (locR (kp C) (rfX C) (fun u => rcost (Ls u))).lrun u t p
  | [], _, _, _, _ => rfl
  | o :: t, h, p, hw, hb => by
    have hw' : WF C t := fun q hq => hw q (List.mem_cons_of_mem _ hq)
    simp only [hobsF, Local.lrun]
    by_cases hu : (kp C).owner o = u
    · obtain ⟨e, hb'⟩ := stepC_own C Ls hLs o u sm ac hu (hw o List.mem_cons_self) h p hb
      simp only [hu, if_true, List.singleton_append, e]
      exact congrArg _ (linkC u sm ac t _ _ hw' hb')
    · simp only [hu, if_false, List.nil_append]
      exact linkC u sm ac t _ _ hw' (stepC_other C Ls hLs o u sm ac hu (hw o List.mem_cons_self) h p hb)

/-- **The hardware kernel with the real restore program implements the cold-restore
spec exactly**, full x86 costs included. -/
theorem x86F_refines_cold (u : Tn) (t : List ((kp C).Op Tn)) (hw : WF C t) (s : MSt)
    (hI : Inv C s) :
    hobsF C Ls u t (h0 s) = view u ((KC C Ls).run t ((kp C).init s)) := by
  rw [(locR (kp C) (rfX C) (fun u => rcost (Ls u))).local_view_eq u _ ((kp C).init s)]
  exact linkC C Ls hLs u s.smap s.ac t (h0 s) _ hw
    ⟨⟨hI, rfl, rfl, fun _ _ _ h => nomatch h⟩, hI, Lo.refl C u s, rfl, rfl, rfl, fun _ => trivial⟩

/-- **Main theorem with the real restore**: refinement, NI (timing included) and
cost-completeness at `swc`. -/
theorem x86F_end_to_end (G : Grounded (VM C) Tn) (s : MSt) (hI : Inv C s)
    (hG : NI .included (G.toDesign (kp C).out) s) :
    (∀ u t, WF C t → hobsF C Ls u t (h0 s) = view u ((KC C Ls).run t ((kp C).init s))) ∧
    NI .included (KC C Ls) ((kp C).init s) ∧
    Provides (KC C Ls) (G.toDesign (kp C).out) ((kp C).init s) s (kp C).π :=
  ⟨fun u t hw => x86F_refines_cold C Ls hLs u t hw s hI,
    coldR_cost_complete (kp C) (rfX C) _ .included G s hG⟩

end FormLang.X86.Cold
