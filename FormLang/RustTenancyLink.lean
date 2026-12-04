import FormLang.RustLink2
import FormLang.TenancyLink2

/-!
# (f) Rust-side admission discharges the TenancyLink2 hypotheses

`TenancyLink2.hw_refines_kernel2` / `full_end_to_end` assume the trace is
well formed (`WF`): every Linux access and every side-door access targets an
address owned by the issuing tenant, side programs contain no raw `.cold`, and
branch conditions read only the tenant's own memory (`OwnC`).

Here we state the Rust side's admission discipline and show it implies `WF`:
an access is admitted only when the extracted capability check
`check k cap (own addr) right` passes for a capability held by the issuing
tenant (the `self.check(cap, owner, right)?` / `checkM` gate in `sidedoor.rs`,
with `owner` = page owner, which is what `hal::uaccess` range-containment
establishes). The extracted `checkM` passing is exactly `check = true`
(`checkM_ok`), and `check_sound` makes the capability's tenant the page owner.
Tenants are Rust tenant ids (`Nat`).
-/

namespace FormLang.RustTenancyLink
open FormLang FormLang.RustGen FormLang.RustLink2
open FormLang.Tenancy FormLang.Tenancy.Link2

variable (n : Nat) (own : Nat → Nat) (k : KernelSt) (r : Nat)

/-- Rust admission of a side-door program for capability `cap`. -/
def UAdm (u : Nat) (cap : SideCap) : Prog VOp VSt → Prop
  | .op (.acc o) => check k cap (own o.addr) r = true
  | .op .cold => False
  | .skip => True
  | .seq p q => UAdm u cap p ∧ UAdm u cap q
  | .ite c p q => OwnC own u c ∧ UAdm u cap p ∧ UAdm u cap q
  | .rep _ p => UAdm u cap p

/-- Rust admission of a kernel op: the issuing tenant holds a capability that
passes the extracted check against the owner of every address it touches. -/
def OpAdm : (kp n).Op Nat → Prop
  | .lin u l => ∃ cap : SideCap, cap.tenant = u ∧ check k cap (own l.addr) r = true
  | .side u q => ∃ cap : SideCap, cap.tenant = u ∧ UAdm own k r u cap q
  | _ => True

theorem uadm_wq {u : Nat} {cap : SideCap} (hu : cap.tenant = u) :
    ∀ q, UAdm own k r u cap q → Wq own u q
  | .op (.acc o), h => by
      show own o.addr = u; rw [← hu]; exact ((RustLink.check_sound h).1).symm
  | .op .cold, h => h.elim
  | .skip, _ => trivial
  | .seq p q, h => ⟨uadm_wq hu p h.1, uadm_wq hu q h.2⟩
  | .ite _ p q, h => ⟨h.1, uadm_wq hu p h.2.1, uadm_wq hu q h.2.2⟩
  | .rep _ p, h => uadm_wq hu p h

theorem opAdm_ok (o : (kp n).Op Nat) (h : OpAdm n own k r o) : OkOp n own o := by
  cases o with
  | lin u l => obtain ⟨cap, hu, hc⟩ := h; show own l.addr = u; rw [← hu]; exact (RustLink.check_sound hc).1.symm
  | side u q => obtain ⟨cap, hu, hq⟩ := h; exact uadm_wq own k r hu q hq
  | _ => trivial

/-- **Rust admission ⇒ `WF`.** -/
theorem admitted_wf (t : List ((kp n).Op Nat)) (h : ∀ o ∈ t, OpAdm n own k r o) : WF n own t :=
  fun o ho => opAdm_ok n own k r o (h o ho)

/-- **Hardware refinement for Rust-admitted traces** (`hw_refines_kernel2`
with its `WF` hypothesis discharged by the Rust capability gate). -/
theorem rust_admitted_refines (u : Nat) (t : List ((kp n).Op Nat))
    (h : ∀ o ∈ t, OpAdm n own k r o) (s : SetHw.S Nat) :
    hobs n own u t (h0 s) = view u (((kp n).Kernel Nat).run (t.map (liftOp n)) ((kp n).init (v0 s))) :=
  hw_refines_kernel2 n own u t (admitted_wf n own k r t h) s

/-- The extracted `checkM` gate succeeding is exactly the `check` used by `OpAdm`. -/
theorem checkM_ok {cap : SideCap} {owner right : Nat} {s s' : W} {a : Unit}
    (h : run (checkM cap owner right) s = (.ok a, s')) : check s.kern cap owner right = true := by
  simp only [checkM, run_bind, run_get, run_throw, run_pure, run_ite] at h
  by_cases hc : check s.kern cap owner right = true
  · exact hc
  · simp [hc] at h

/-- Sufficient condition for `OwnC`: a branch that reads only register/cache/TLB
state (no memory), e.g. the side door's census/pending-flush tests. -/
theorem ownC_of_nomem (u : Nat) (c : VSt → Bool)
    (hc : ∀ s s' : VSt, s.reg = s'.reg → s.cache = s'.cache → s.tlb = s'.tlb → c s = c s') :
    OwnC own u c := fun s s' _ hr hca ht => hc s s' hr hca ht

end FormLang.RustTenancyLink
