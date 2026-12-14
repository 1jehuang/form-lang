import FormLang.X86RestoreHw

/-!
# Refinement between the x86 machine state and the trap model (CPL and `cs`)

`X86.MSt` (used by `X86RestoreHw.hstepF`) records the privilege level as a field `cpl`.
`Sys.X86Trap.St` records the code segment selector `cs`, and its CPL is `cs % 4`.
`CplRef m t` says the two describe the same CPU privilege: `m.cpl = t.cs % 4`.

Results:

* `img m t`: the `MSt` image of trap state `t` (overwrite `cpl` with `t`'s CPL).
  `cplRef_iff_img`: `CplRef m t ↔ img m t = m`.
* `Entry`: the two modeled entry events (IDT delivery, `SYSCALL`), `Entry.apply`.
  `entry_cs`: every entry loads `cs = KCS`. `cplRef_entry`: for every MSt `m`
  and trap state `t` (no relation needed beforehand), `kern m` refines `e.apply t`,
  so `CplRef` is re-established by the entry on both sides.
* `kern_eq_img_entry`: `kern m = img m (e.apply t)`: `kern` is exactly the `MSt`
  image of the real trap entry state.
* `hstepF_restore_entry`: `hstepF`'s restore step equals the same step written
  with `img h.m (e.apply t)` in place of `kern h.m`, for every entry event `e` and
  every trap state `t`. So the `kern` in `hstepF` is a derived step: the trap
  model's entry, projected through the refinement.
* `user_to_kernel`: if the tenant runs at CPL 3 related to `t`, entry moves both
  sides from CPL 3 to CPL 0 and keeps them related.

Remaining assumptions (not proved here): the refinement covers only CPL / `cs`.
The other components (GPRs vs `reg`, `mem`, `rsp`, `rip`, GS bases, page tables) are
not related, so this does not show that the restore code `rseq` runs inside the
trap model's handler body `f`, nor that `irq_roundtrip`/`syscall_roundtrip` and
`hstepF` compose into one CPU execution. That entry happens before each restore is
the modeling choice in `hstepF` itself.
-/

namespace FormLang.Architecture.X86TrapRefine
open FormLang FormLang.Tenancy FormLang.X86 FormLang.X86.Ni FormLang.X86.Link
  FormLang.X86.Restore FormLang.X86.RestoreHw

abbrev TSt := Sys.X86Trap.St

/-- The refinement relation on privilege: `MSt.cpl` is the trap model's `cs % 4`. -/
def CplRef (m : MSt) (t : TSt) : Prop := m.cpl = Sys.X86Trap.cpl t

/-- The `MSt` image of a trap state: take `m` and set its CPL from `t.cs`. -/
def img (m : MSt) (t : TSt) : MSt := { m with cpl := Sys.X86Trap.cpl t }

theorem cplRef_img (m : MSt) (t : TSt) : CplRef (img m t) t := rfl

theorem cplRef_iff_img (m : MSt) (t : TSt) : CplRef m t ↔ img m t = m := by
  constructor
  · intro h; cases m; simp_all [img, CplRef]
  · intro h; rw [← h]; rfl

/-- The modeled kernel entry events of the trap model. -/
inductive Entry
  | irq (handler : Nat) (gf : Nat → Nat)
  | syscall

def Entry.apply : Entry → TSt → TSt
  | .irq handler gf, t => Sys.X86Trap.deliver handler gf t
  | .syscall, t => Sys.X86Trap.syscallEv t

/-- Every modeled entry loads the kernel code selector. -/
theorem entry_cs (e : Entry) (t : TSt) : (e.apply t).cs = Sys.X86Trap.KCS := by
  cases e <;> rfl

theorem entry_cpl (e : Entry) (t : TSt) : Sys.X86Trap.cpl (e.apply t) = 0 := by
  simp [Sys.X86Trap.cpl, entry_cs, Sys.X86Trap.KCS]

/-- Entry re-establishes the refinement: `kern` on `MSt` matches entry on the trap side. -/
theorem cplRef_entry (e : Entry) (m : MSt) (t : TSt) : CplRef (kern m) (e.apply t) := by
  simp [CplRef, kern, entry_cpl]

/-- In particular the refinement is preserved by the paired steps. -/
theorem cplRef_preserved (e : Entry) (m : MSt) (t : TSt) (_ : CplRef m t) :
    CplRef (kern m) (e.apply t) := cplRef_entry e m t

theorem cplRef_deliver (handler : Nat) (gf : Nat → Nat) (m : MSt) (t : TSt) :
    CplRef (kern m) (Sys.X86Trap.deliver handler gf t) := cplRef_entry (.irq handler gf) m t

theorem cplRef_syscall (m : MSt) (t : TSt) :
    CplRef (kern m) (Sys.X86Trap.syscallEv t) := cplRef_entry .syscall m t

/-- `kern` is exactly the `MSt` image of the real trap entry state. -/
theorem kern_eq_img_entry (e : Entry) (m : MSt) (t : TSt) : kern m = img m (e.apply t) := by
  simp [img, kern, entry_cpl]

/-- From user mode, entry moves both sides from CPL 3 to CPL 0, related throughout. -/
theorem user_to_kernel (e : Entry) (m : MSt) (t : TSt) (h : CplRef m t) (h3 : m.cpl = 3) :
    Sys.X86Trap.cpl t = 3 ∧ (kern m).cpl = 0 ∧ Sys.X86Trap.cpl (e.apply t) = 0 ∧
      CplRef (kern m) (e.apply t) :=
  ⟨h ▸ h3, rfl, entry_cpl e t, cplRef_entry e m t⟩

variable {Tn : Type} [DecidableEq Tn] (C : Cfg Tn) (Ls : Tn → List Nat)

/-- The restore step of `hstepF` with `kern` replaced by the image of a real trap entry. -/
def hstepEntry (e : Entry) (t : TSt) (u : Tn) (k : Nat) (h : HS Tn) :
    HS Tn × Nat × Cost Res :=
  match h.snaps u k with
  | some sn =>
    (HS.mk (runI (rseq C u sn (Ls u)) (img h.m (e.apply t))).1
        (tupd h.reg u sn.reg) (tupd h.seed u (h.seed u + 1)) h.snaps, 1,
      swc + (runI (rseq C u sn (Ls u)) (img h.m (e.apply t))).2)
  | none => (h, 0, swc + 0)

/-- **`kern` in `hstepF` is derived**: the restore step equals the step run on the `MSt`
image of the trap model's entry state, for every entry event and trap state. -/
theorem hstepF_restore_entry (e : Entry) (t : TSt) (u : Tn) (k : Nat) (h : HS Tn) :
    hstepF C Ls (.restore u k) h = hstepEntry C Ls e t u k h := by
  cases hs : h.snaps u k <;> simp only [hstepF, hstepEntry, hs, kern_eq_img_entry e h.m t]

end FormLang.Architecture.X86TrapRefine
