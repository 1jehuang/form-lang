import FormLang.X86Restore
import FormLang.Sys.X86Trap

/-!
# The kernel with the real restore sequence, and its exact costs

`TenancyLinkX86.hstep` restores with the model operation `rmix` (it reloads TLB, PSC and
data-cache slices). `hstepF` is the same hardware kernel except that `restore u k` runs
the concrete x86 program `rseq` (`mov; invpcid 1; direct-map stores`) on the shared
machine, so after a restore `u` really refills its TLB/PSC and runs on the current data
cache.

The price list is exact:

* `restore_price`: a successful restore costs exactly `swc + rcost (Ls u)`, where
  `rcost` counts the 2 setup instructions, the `invpcid` and three instructions plus one
  store (with its data-cache cost) per word of `u`'s partition. It depends only on the
  public layout `Ls u`.
* The refills are not hidden in the price of restore: they are charged, with their exact
  x86 costs, to `u`'s later instructions (TLB and PSC misses, page walks).

The kernel spec `kp.Kernel` charges `cSnap` for restore and restores the TLB slice, so
`hobsF` is not equal to the spec view (this is why `x86_refines_kernel` is stated for
`rmix`). Instead noninterference is proved directly on the hardware:

* `stepF_own`, `stepF_other`: the unwinding conditions for the two-run relation `B2`
  (same `u`-view, registers and snapshots; isolation invariant on both).
* `hobsF_ni`: `u`'s observations (results and full x86 costs, refills included) are the
  same in any two runs related for `u`, whatever the other tenants do.
* `x86F_ni`: from any start state satisfying `Inv`, `u`'s observations of a well-formed
  trace equal those of the trace purged of everyone else's operations.

Assumed, not proved: `Ls u` lists exactly `u`'s addresses (`hLs`). The CPL switch
`kern` is tied to the modeled entry (`kern_eq_irq`, `kern_eq_syscall`); that `MSt` and the
trap model `Sys.X86Trap.St` describe the same CPU is not proved here.
-/

namespace FormLang.X86.RestoreHw
open FormLang FormLang.Tenancy FormLang.X86 FormLang.X86.Ni FormLang.X86.Link
  FormLang.X86.Restore

variable {Tn : Type} [DecidableEq Tn] (C : Cfg Tn) (Ls : Tn → List Nat)

/-- Kernel entry: the restore runs in supervisor mode (CPL 0). Tenant code runs at
CPL 3 (`enter`), and the restore's direct-map stores are supervisor-only, so the
kernel must switch privilege before running `rseq`. -/
def kern (s : MSt) : MSt := { s with cpl := 0 }

/-! ### `kern` is the CPL produced by the modeled hardware entry

The kernel is entered either by interrupt/exception delivery through an IDT gate
(`Sys.X86Trap.deliver`, which loads the gate's target selector `KCS`, RPL 0) or by
`SYSCALL` (`Sys.X86Trap.syscallEv`, which loads `KCS` from `IA32_STAR`). In both
cases the resulting CPL is 0, so `kern` is exactly "set CPL to what entry produces". -/

/-- Interrupt/exception delivery lands at CPL 0, from any interrupted state. -/
theorem entry_cpl_irq (handler : Nat) (gf : Nat → Nat) (t : Sys.X86Trap.St) :
    Sys.X86Trap.cpl (Sys.X86Trap.deliver handler gf t) = 0 := by
  simp [Sys.X86Trap.cpl, Sys.X86Trap.deliver, Sys.X86Trap.KCS]

/-- `SYSCALL` lands at CPL 0, from any calling state. -/
theorem entry_cpl_syscall (t : Sys.X86Trap.St) :
    Sys.X86Trap.cpl (Sys.X86Trap.syscallEv t) = 0 := by
  simp [Sys.X86Trap.cpl, Sys.X86Trap.syscallEv, Sys.X86Trap.KCS]

/-- `kern` sets the CPL that interrupt delivery produces. -/
theorem kern_eq_irq (handler : Nat) (gf : Nat → Nat) (t : Sys.X86Trap.St) (s : MSt) :
    kern s = { s with cpl := Sys.X86Trap.cpl (Sys.X86Trap.deliver handler gf t) } := by
  rw [entry_cpl_irq]; rfl

/-- `kern` sets the CPL that `SYSCALL` produces. -/
theorem kern_eq_syscall (t : Sys.X86Trap.St) (s : MSt) :
    kern s = { s with cpl := Sys.X86Trap.cpl (Sys.X86Trap.syscallEv t) } := by
  rw [entry_cpl_syscall]; rfl

/-- Once entry has happened (CPL 0), `kern` is the identity. -/
theorem kern_of_cpl0 (s : MSt) (h : s.cpl = 0) : kern s = s := by
  cases s; simp_all [kern]

/-- The hardware kernel with the concrete restore sequence, run after kernel entry. -/
def hstepF : (kp C).Op Tn → HS Tn → HS Tn × Nat × Cost Res
  | .restore u k, h => match h.snaps u k with
    | some sn =>
      (HS.mk (runI (rseq C u sn (Ls u)) (kern h.m)).1 (tupd h.reg u sn.reg)
          (tupd h.seed u (h.seed u + 1)) h.snaps, 1, swc + (runI (rseq C u sn (Ls u)) (kern h.m)).2)
    | none => (h, 0, swc + 0)
  | o, h => hstep C o h

def hobsF (u : Tn) : List ((kp C).Op Tn) → HS Tn → List (Nat × Cost Res)
  | [], _ => []
  | o :: t, h => (if (kp C).owner o = u then [(hstepF C Ls o h).2] else []) ++
      hobsF u t (hstepF C Ls o h).1

variable (hLs : ∀ u a, a ∈ Ls u ↔ C.own a = u)
include hLs

/-- **Exact price of the real restore**: public, from the layout only. -/
theorem restore_price (u : Tn) (k : Nat) (h : HS Tn) (sn : MSt) (hs : h.snaps u k = some sn) :
    (hstepF C Ls (.restore u k) h).2 = (1, swc + rcost (Ls u)) := by
  obtain ⟨r, e⟩ := rseq_spec C (Ls u) u (kern h.m) sn (by simp [kern]) (hLs u)
  simp only [hstepF, hs, e]

omit hLs in
/-- Snapshot tables agree on `u`'s view and registers. -/
def SR2 (u : Tn) : Option MSt → Option MSt → Prop
  | none, none => True
  | some a, some b => Lo C u a b ∧ a.reg = b.reg
  | _, _ => False

omit hLs in
/-- Two hardware states related for `u`. -/
def B2 (u : Tn) (sm ac : Bool) (h1 h2 : HS Tn) : Prop :=
  HG C sm ac h1 ∧ HG C sm ac h2 ∧ Lo C u h1.m h2.m ∧ h1.reg u = h2.reg u ∧
    ∀ k, SR2 C u (h1.snaps u k) (h2.snaps u k)

omit hLs in
theorem hstepF_ne (o : (kp C).Op Tn) (h : HS Tn) (ho : ∀ u k, o ≠ .restore u k) :
    hstepF C Ls o h = hstep C o h := by
  cases o with
  | restore u k => exact absurd rfl (ho u k)
  | _ => rfl

theorem stepF_own (o : (kp C).Op Tn) (u : Tn) (sm ac : Bool) (hu : (kp C).owner o = u)
    (ho : OkOp C o) (h1 h2 : HS Tn) (hb : B2 C u sm ac h1 h2) :
    (hstepF C Ls o h1).2 = (hstepF C Ls o h2).2 ∧
      B2 C u sm ac (hstepF C Ls o h1).1 (hstepF C Ls o h2).1 := by
  obtain ⟨⟨i1, m1, a1, n1⟩, ⟨i2, m2, a2, n2⟩, hL, hr, hS⟩ := hb
  have body : ∀ q : Prog (VOp Tn) MSt, Wq C u q →
      (hbody C u q h1).2 = (hbody C u q h2).2 ∧
        B2 C u sm ac (hbody C u q h1).1 (hbody C u q h2).1 := by
    intro q hq
    have hR : Rl C u (sw u h1) (sw u h2) := ⟨i1, i2, hL, hr, m1.trans m2.symm, a1.trans a2.symm⟩
    obtain ⟨⟨j1, j2, e3, e2, -, -⟩, ec⟩ := sim_prog C u q hq _ _ hR
    obtain ⟨c1, c2⟩ := ctx_prog C q (sw u h1)
    obtain ⟨d1, d2⟩ := ctx_prog C q (sw u h2)
    refine ⟨?_, ⟨j1, c1.trans m1, c2.trans a1, n1⟩, ⟨j2, d1.trans m2, d2.trans a2, n2⟩, e3, ?_, hS⟩
    · simp only [hbody, e2, ec]
    · simp only [hbody, tupd, if_true]; exact e2
  cases o with
  | lin v l => have hu : v = u := hu; subst hu; exact body (.op (.ins l.1 l.2)) ho
  | side v q => have hu : v = u := hu; subst hu; exact body q ho
  | share v f =>
    have hu : v = u := hu; subst hu
    refine ⟨?_, ⟨i1, m1, a1, n1⟩, ⟨i2, m2, a2, n2⟩, hL, hr, hS⟩
    show (h1.reg v 0, swc + 0) = (h2.reg v 0, swc + 0)
    rw [hr]
  | snap v k =>
    have hu : v = u := hu; subst hu
    refine ⟨rfl, ⟨i1, m1, a1, snaps_inv C sm ac v k h1 ⟨i1, m1, a1, n1⟩⟩,
      ⟨i2, m2, a2, snaps_inv C sm ac v k h2 ⟨i2, m2, a2, n2⟩⟩, hL, hr, fun j => ?_⟩
    simp only [hstepF, hstep, tupd, supd, if_true]
    split
    · exact ⟨hL, hr⟩
    · exact hS j
  | fork v k =>
    have hu : v = u := hu; subst hu
    refine ⟨rfl, ⟨i1, m1, a1, snaps_inv C sm ac v k h1 ⟨i1, m1, a1, n1⟩⟩,
      ⟨i2, m2, a2, snaps_inv C sm ac v k h2 ⟨i2, m2, a2, n2⟩⟩, hL, hr, fun j => ?_⟩
    simp only [hstepF, hstep, tupd, supd, if_true]
    split
    · exact ⟨hL, hr⟩
    · exact hS j
  | restore v k =>
    have hu : v = u := hu; subst hu
    have hs := hS k
    simp only [hstepF]
    cases e1 : h1.snaps v k with
    | none =>
      cases e2 : h2.snaps v k with
      | none => exact ⟨rfl, ⟨i1, m1, a1, n1⟩, ⟨i2, m2, a2, n2⟩, hL, hr, hS⟩
      | some _ => rw [e1, e2] at hs; exact False.elim hs
    | some sn1 =>
      cases e2 : h2.snaps v k with
      | none => rw [e1, e2] at hs; exact False.elim hs
      | some sn2 =>
        rw [e1, e2] at hs
        obtain ⟨r1, f1⟩ := rseq_spec C (Ls v) v (kern h1.m) sn1 (by simp [kern]) (hLs v)
        obtain ⟨r2, f2⟩ := rseq_spec C (Ls v) v (kern h2.m) sn2 (by simp [kern]) (hLs v)
        simp only [f1, f2]
        exact ⟨trivial, ⟨rmixF_inv C v i1 (n1 v k sn1 e1), m1, a1, n1⟩,
          ⟨rmixF_inv C v i2 (n2 v k sn2 e2), m2, a2, n2⟩, rmixF_own C v hL hs.1.1,
          by simp only [tupd, if_true]; exact hs.2, hS⟩

/-- Another tenant's step keeps the invariant and leaves `u`'s view, registers and
snapshots unchanged. -/
theorem stepF_other (o : (kp C).Op Tn) (u : Tn) (sm ac : Bool) (hu : (kp C).owner o ≠ u)
    (ho : OkOp C o) (h : HS Tn) (hg : HG C sm ac h) :
    HG C sm ac (hstepF C Ls o h).1 ∧ Lo C u (hstepF C Ls o h).1.m h.m ∧
      (hstepF C Ls o h).1.reg u = h.reg u ∧ (hstepF C Ls o h).1.snaps u = h.snaps u := by
  obtain ⟨hI, hsm, hac, hsn⟩ := hg
  have body : ∀ (v : Tn) (q : Prog (VOp Tn) MSt), v ≠ u → Wq C v q →
      HG C sm ac (hbody C v q h).1 ∧ Lo C u (hbody C v q h).1.m h.m ∧
        (hbody C v q h).1.reg u = h.reg u ∧ (hbody C v q h).1.snaps u = h.snaps u := by
    intro v q hv hq
    obtain ⟨i1, l1, m1, a1⟩ := frame C u v hv q hq (sw v h) hI
    refine ⟨⟨i1, m1.trans hsm, a1.trans hac, hsn⟩, l1, ?_, rfl⟩
    simp only [hbody, tupd, Ne.symm hv, if_false]
  cases o with
  | lin v l => exact body v _ hu ho
  | side v q => exact body v q hu ho
  | share v f => exact ⟨⟨hI, hsm, hac, hsn⟩, Lo.refl C u _, rfl, rfl⟩
  | snap v k =>
    have hv : u ≠ v := Ne.symm hu
    refine ⟨⟨hI, hsm, hac, snaps_inv C sm ac v k h ⟨hI, hsm, hac, hsn⟩⟩, Lo.refl C u _, rfl, ?_⟩
    simp only [hstepF, hstep, tupd, hv, if_false]
  | fork v k =>
    have hv : u ≠ v := Ne.symm hu
    refine ⟨⟨hI, hsm, hac, snaps_inv C sm ac v k h ⟨hI, hsm, hac, hsn⟩⟩, Lo.refl C u _, rfl, ?_⟩
    simp only [hstepF, hstep, tupd, hv, if_false]
  | restore v k =>
    have hv : u ≠ v := Ne.symm hu
    simp only [hstepF]
    cases hh : h.snaps v k with
    | none => exact ⟨⟨hI, hsm, hac, hsn⟩, Lo.refl C u _, rfl, rfl⟩
    | some sn =>
      obtain ⟨r, f⟩ := rseq_spec C (Ls v) v (kern h.m) sn (by simp [kern]) (hLs v)
      simp only [f]
      refine ⟨⟨rmixF_inv C v hI (hsn v k sn hh), hsm, hac, hsn⟩,
        rmixF_other C u v (Ne.symm hv) (kern h.m) sn, ?_, trivial⟩
      simp only [tupd, hv, if_false]

theorem B2.other_l {u : Tn} {sm ac : Bool} {o : (kp C).Op Tn} (hu : (kp C).owner o ≠ u)
    (ho : OkOp C o) {h1 h2 : HS Tn} (hb : B2 C u sm ac h1 h2) :
    B2 C u sm ac (hstepF C Ls o h1).1 h2 := by
  obtain ⟨g, l, r, s⟩ := stepF_other C Ls hLs o u sm ac hu ho h1 hb.1
  exact ⟨g, hb.2.1, Lo.trans C l hb.2.2.1, r.trans hb.2.2.2.1, fun k => by
    rw [s]; exact hb.2.2.2.2 k⟩

/-- **Noninterference with the real restore**: `u`'s observations, with full x86 costs
including TLB/PSC refills after restores, are the same on any two related machines,
whatever operations other tenants interleave. -/
theorem hobsF_ni (u : Tn) (sm ac : Bool) : ∀ (t : List ((kp C).Op Tn)) (h1 h2 : HS Tn),
    WF C t → B2 C u sm ac h1 h2 →
      hobsF C Ls u t h1 = hobsF C Ls u (t.filter fun o => (kp C).owner o = u) h2
  | [], _, _, _, _ => rfl
  | o :: t, h1, h2, hw, hb => by
    have hw' : WF C t := fun q hq => hw q (List.mem_cons_of_mem _ hq)
    by_cases hu : (kp C).owner o = u
    · obtain ⟨e, hb'⟩ := stepF_own C Ls hLs o u sm ac hu (hw o List.mem_cons_self) h1 h2 hb
      simp only [hobsF, List.filter_cons, hu, decide_true, if_true, List.singleton_append, e]
      exact congrArg _ (hobsF_ni u sm ac t _ _ hw' hb')
    · simp only [hobsF, List.filter_cons, hu, decide_false, if_false, List.nil_append,
        Bool.false_eq_true]
      exact hobsF_ni u sm ac t _ _ hw' (B2.other_l C Ls hLs hu (hw o List.mem_cons_self) hb)

/-- **x86 kernel with concrete restore is noninterfering**, timing included: from any
start state satisfying the isolation invariant, `u`'s observations of a well-formed trace
equal those of its own operations alone. -/
theorem x86F_ni (u : Tn) (t : List ((kp C).Op Tn)) (hw : WF C t) (s : MSt) (hI : Inv C s) :
    hobsF C Ls u t (h0 s) = hobsF C Ls u (t.filter fun o => (kp C).owner o = u) (h0 s) :=
  hobsF_ni C Ls hLs u s.smap s.ac t _ _ hw
    ⟨⟨hI, rfl, rfl, fun _ _ _ h => nomatch h⟩, ⟨hI, rfl, rfl, fun _ _ _ h => nomatch h⟩,
      Lo.refl C u s, rfl, fun _ => trivial⟩

/-- Two start states that agree on `u`'s view and registers give `u` the same
observations of the same trace (the other tenants' initial data is not observable). -/
theorem x86F_ni_start (u : Tn) (t : List ((kp C).Op Tn)) (hw : WF C t) (s1 s2 : MSt)
    (h1 : Inv C s1) (h2 : Inv C s2) (hL : Lo C u s1 s2) (hr : s1.reg = s2.reg)
    (hsm : s1.smap = s2.smap) (hac : s1.ac = s2.ac) :
    hobsF C Ls u t (h0 s1) = hobsF C Ls u (t.filter fun o => (kp C).owner o = u) (h0 s2) :=
  hobsF_ni C Ls hLs u s1.smap s1.ac t _ _ hw
    ⟨⟨h1, rfl, rfl, fun _ _ _ h => nomatch h⟩, ⟨h2, hsm.symm, hac.symm, fun _ _ _ h => nomatch h⟩,
      hL, by simp only [h0, hr], fun _ => trivial⟩

end FormLang.X86.RestoreHw
