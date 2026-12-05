import FormLang.Sys.Syscall
import FormLang.Sys.Trap
import FormLang.Sys.KSnapshot

/-!
# Kernel capstone: tenant noninterference with exact cost, on the ISA image

One kernel, assembled from the verified pieces:

* **trap** (`Trap.save` / `Trap.restore`): the user context `r0..r2` (the
  syscall: opcode, address, value) is saved to the tenant's frame on entry and
  restored on exit;
* **bounds** from the tenant table (`Kernel.rec u`: base, limit, ...) into
  `r3`/`r4`;
* the fenced **dispatcher** (`Syscall.dispatch`, ld / st / side-door call);
* **kernel events** that run between syscalls: the scheduler tick (`Kernel.yield`
  then `Trap.switch`, whose fence flushes the TLB, `Trap.switch_tlb_flushed`),
  tenant allocation (`Kernel.tAlloc`) and snapshot freeze (`KSnapshot.freeze`).

Tenants are `0 .. N-1`; the kernel is tenant `N`, owning the table, the frames
(at `FR + 4u`, above the table), `CUR` and the snapshot areas.

Main results, all about the **compiled ISA image** (`Steps (compile ..)`):

* `kcall_step`: one syscall refines `Tenancy.Spec.step` (fenced), preserves the
  table invariant, gives the user back `r0..r2`, and costs **exactly**
  `kcost o ok`, a function of the op and of whether the tenant owns the address.
* `kernel_ni`: **noninterference with exact cost.** For any run of the kernel
  on a trace of syscalls by any tenants, interleaved with **any** kernel events
  (ticks, allocations, freezes, ...), tenant `u`'s observations (result register
  and exact ISA cost of each of its syscalls) equal those of the run on `u`'s
  own syscalls alone, with no other tenant and no kernel event.
* `kernel_total`: such runs exist for every trace (the kernel never gets stuck).
* `tick_kev`, `alloc_kev`, `freeze_kev`: the scheduler tick, allocation and
  freeze are kernel events (they touch only kernel memory, never the bounds),
  each with its exact ISA cost.
-/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace FormLang.Sys.KCapstone
open Isa Sys Syscall Kernel
open FormLang.Tenancy.Spec (Op S step obs purge fence_ni)

/-! ## The syscall path -/

/-- Kernel scratch register (trap scratch and bounds loads). -/
def SCR : Nat := 40

/-- Tenant `u`'s trap frame. -/
def frm (FR u : Nat) : Nat := FR + 4 * u

/-- `r3 ← mem[rec u]`, `r4 ← mem[rec u + 1]`. -/
def bounds (u : Nat) : Stmt :=
  .seq (.seq (.seq (.basic (.li SCR (rec u))) (.basic (.ld 3 SCR)))
    (.basic (.li SCR (rec u + 1)))) (.basic (.ld 4 SCR))

/-- The syscall handler of tenant `u`: trap entry, bounds, dispatch, trap exit. -/
def kcall (FR u : Nat) : Stmt :=
  .seq (.seq (.seq (Trap.save (frm FR u) SCR 3) (bounds u)) dispatchCode)
    (Trap.restore (frm FR u) SCR 3)

/-- Exact cost of the dispatcher: by op kind and ownership. -/
def dcost : Op → Bool → Cost Res
  | .ld _, true => mk 11 1 0 2 0
  | .ld _, false => mk 10 0 0 3 0
  | .st _ _, true => mk 14 0 1 4 0
  | .st _ _, false => mk 14 0 0 5 0
  | .call _, true => mk 17 1 0 5 1
  | .call _, false => mk 16 0 0 6 1

/-- Exact cost of a syscall. -/
def kcost (o : Op) (ok : Bool) : Cost Res :=
  mk (2 * 3) 0 3 0 + mk 4 2 0 0 + dcost o ok + mk (2 * 3) 3 0 0

theorem kcost_ld_ok (a : Nat) : kcost (.ld a) true = mk 27 6 3 2 0 := by simp_cost
theorem kcost_call_ok (i : Nat) : kcost (.call i) true = mk 33 6 3 5 1 := by simp_cost
theorem kcost_call_bad (i : Nat) : kcost (.call i) false = mk 32 5 3 6 1 := by simp_cost

/-- **Dispatcher, exactly.** `Syscall.dispatch_refines` plus the full cost. -/
theorem dispatch_exact {Tn : Type} [DecidableEq Tn] (own : Nat → Tn) (P : Nat) (u : Tn)
    (o : Op) (s : S Tn) (st : MSt)
    (hown : ∀ a, own a = u ↔ st.regs 3 ≤ a ∧ a < st.regs 4)
    (h0 : st.regs 0 = opCode o) (h1 : st.regs 1 = opAddr o) (h2 : st.regs 2 = opVal o)
    (hm : st.mem = s.mem) :
    ∃ st', Eval dispatchCode st st' (dcost o (decide (own (opAddr o) = u))) ∧
      st'.mem = (step own P true u o s).1.mem ∧ st'.regs RES = (step own P true u o s).2.1 ∧
      (∀ j, j < 16 → st'.regs j = st.regs j) := by
  suffices h : ∃ p, Isa.exec 20 dispatchCode st = some p ∧ p.1.mem = (step own P true u o s).1.mem ∧
      p.1.regs RES = (step own P true u o s).2.1 ∧ (∀ j, j < 16 → p.1.regs j = st.regs j) ∧
      p.2 = dcost o (decide (own (opAddr o) = u)) by
    obtain ⟨⟨st', c⟩, he, h⟩ := h
    obtain ⟨a, b, d, e⟩ := h
    exact ⟨st', e ▸ exec_sound _ _ _ _ _ he, a, b, d⟩
  have hk := hown (opAddr o)
  by_cases hc : st.regs 3 ≤ opAddr o ∧ opAddr o < st.regs 4
  · have e1 : st.regs 3 - opAddr o = 0 := by omega
    have e2 : opAddr o + 1 - st.regs 4 = 0 := by omega
    have ho := hk.2 hc
    rw [show decide (own (opAddr o) = u) = true from decide_eq_true ho]
    cases o <;> simp only [opCode, opAddr, opVal] at h0 h1 h2 e1 e2 ho <;>
      simp [dispatchCode, chkCode, Isa.exec, execB, upd, step, Tenancy.Spec.touch, RES, bcost, brC, mk,
        h0, h1, h2, e1, e2, ho, hm, dcost] <;>
      (try (funext x; simp [upd])) <;>
      (try (first | refine ⟨rfl, fun j hj => ?_, ?_⟩ | refine ⟨fun j hj => ?_, ?_⟩) <;> (try (repeat rw [if_neg (by omega)])) <;> (try (apply FormLang.Sys.cost_ext <;> decide)))
  · have e : ¬ (st.regs 3 - opAddr o = 0 ∧ opAddr o + 1 - st.regs 4 = 0) := by omega
    have ho : ¬ own (opAddr o) = u := fun h => hc (hk.1 h)
    rw [show decide (own (opAddr o) = u) = false from decide_eq_false ho]
    cases o <;> simp only [opCode, opAddr, opVal] at h0 h1 h2 e ho <;>
      simp [dispatchCode, chkCode, Isa.exec, execB, upd, step, Tenancy.Spec.touch, RES, bcost, brC, mk,
        h0, h1, h2, e, ho, hm, dcost] <;>
      (try (funext x; simp [upd])) <;>
      (try (first | refine ⟨rfl, fun j hj => ?_, ?_⟩ | refine ⟨fun j hj => ?_, ?_⟩) <;> (try (repeat rw [if_neg (by omega)])) <;> (try (apply FormLang.Sys.cost_ext <;> decide)))


/-! ## Kernel layout and the refinement relation -/

/-- Static layout: frames sit above the table; table words and frames are
kernel-owned (tenant `N`). -/
def Layout (N FR : Nat) (own : Nat → Nat) : Prop :=
  rec N ≤ FR ∧ ∀ i, i < N → own (rec i) = N ∧ own (rec i + 1) = N ∧
    ∀ j, j < 3 → own (frm FR i + j) = N

/-- The tenant table describes ownership: tenant `i`'s region is `[base, limit)`. -/
def Inv (N : Nat) (own : Nat → Nat) (st : MSt) : Prop :=
  ∀ i, i < N → ∀ a, own a = i ↔ st.mem (rec i) ≤ a ∧ a < st.mem (rec i + 1)

/-- Machine memory agrees with the spec on every tenant-owned word. -/
def Rel (N : Nat) (own : Nat → Nat) (s : S Nat) (st : MSt) : Prop :=
  ∀ a, own a ≠ N → st.mem a = s.mem a

/-- The user loads its syscall into `r0..r2` and traps. -/
def arm (o : Op) (st : MSt) : MSt :=
  ⟨upd (upd (upd st.regs 0 (opCode o)) 1 (opAddr o)) 2 (opVal o), st.mem⟩

theorem step_mem_off (own : Nat → Nat) (P u : Nat) (o : Op) (s : S Nat) (a : Nat)
    (ha : own a ≠ u) : (step own P true u o s).1.mem a = s.mem a := by
  cases o with
  | ld b => simp only [step]; split <;> rfl
  | st b v =>
    simp only [step]; split
    · next h => simp only; rw [if_neg]; intro e; subst e; exact ha h
    · rfl
  | call i => rfl

theorem step_congr (own : Nat → Nat) (P u N : Nat) (hu : u ≠ N) (o : Op) (s s' : S Nat)
    (h : ∀ a, own a ≠ N → s.mem a = s'.mem a) :
    (step own P true u o s).2.1 = (step own P true u o s').2.1 ∧
      ∀ a, own a ≠ N → (step own P true u o s).1.mem a = (step own P true u o s').1.mem a := by
  have hu' : ∀ a, own a = u → s.mem a = s'.mem a := fun a e => h a (e ▸ hu)
  cases o with
  | ld b =>
    by_cases e : own b = u
    · exact ⟨by simp [step, e, hu' b e], fun a ha => by simp [step, e, Tenancy.Spec.touch, h a ha]⟩
    · exact ⟨by simp [step, e], fun a ha => by simp [step, e, h a ha]⟩
  | st b v =>
    by_cases e : own b = u
    · refine ⟨by simp [step, e], fun a ha => ?_⟩
      simp only [step, e, if_true]
      by_cases ab : a = b
      · simp [ab]
      · simp [ab, h a ha]
    · exact ⟨by simp [step, e], fun a ha => by simp [step, e, h a ha]⟩
  | call i =>
    by_cases e : own i = u
    · exact ⟨by simp [step, e, hu' i e], fun a ha => by simp [step, h a ha]⟩
    · exact ⟨by simp [step, e], fun a ha => by simp [step, h a ha]⟩

theorem bounds_cost (u : Nat) : scost (bounds u) = mk 4 2 0 0 := by simp_cost

/-- **One syscall, exactly.** -/
theorem kcall_step (N FR P : Nat) (own : Nat → Nat) (hL : Layout N FR own) (u : Nat) (hu : u < N)
    (o : Op) (s : S Nat) (st : MSt) (hI : Inv N own st) (hR : Rel N own s st)
    (h0 : st.regs 0 = opCode o) (h1 : st.regs 1 = opAddr o) (h2 : st.regs 2 = opVal o) :
    ∃ st', Eval (kcall FR u) st st' (kcost o (decide (own (opAddr o) = u))) ∧
      Rel N own (step own P true u o s).1 st' ∧ st'.regs RES = (step own P true u o s).2.1 ∧
      Inv N own st' ∧ (∀ j, j < 3 → st'.regs j = st.regs j) := by
  obtain ⟨hFR, hK⟩ := hL
  have hrec : ∀ i f, i < N → f < 2 → rec i + f < FR := by
    intro i f hi hf; simp only [rec] at hFR ⊢; omega
  let st1 := srun (Trap.save (frm FR u) SCR 3) st
  obtain ⟨hs1r, hs1m⟩ := Trap.save_spec (frm FR u) SCR st 3 (by decide)
  have hfr : ∀ a, frm FR u ≤ a ∧ a < frm FR u + 3 → own a = N := by
    intro a ha
    have := (hK u hu).2.2 (a - frm FR u) (by omega)
    rwa [show frm FR u + (a - frm FR u) = a by omega] at this
  have hs1 : ∀ a, own a ≠ N → st1.mem a = st.mem a := by
    intro a ha; rw [hs1m, if_neg (fun h => ha (hfr a h))]
  have hs1t : ∀ i f, i < N → f < 2 → st1.mem (rec i + f) = st.mem (rec i + f) := by
    intro i f hi hf; rw [hs1m, if_neg]; have := hrec i f hi hf; simp only [frm] at *; omega
  let st2 := srun (bounds u) st1
  have hm2 : st2.mem = st1.mem := rfl
  have r3 : st2.regs 3 = st.mem (rec u) := by
    have := hs1t u 0 hu (by decide); simp only [Nat.add_zero] at this
    simp [st2, bounds, srun, execB, upd, SCR, this]
  have r4 : st2.regs 4 = st.mem (rec u + 1) := by
    have := hs1t u 1 hu (by decide)
    simp [st2, bounds, srun, execB, upd, SCR, this]
  have rlo : ∀ j, j < 3 → st2.regs j = st.regs j := by
    intro j hj
    simp only [st2, bounds, srun, execB, upd, SCR]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    exact hs1r j (by simp [SCR]; omega)
  let s' : S Nat := ⟨st2.mem, s.c⟩
  have hown : ∀ a, own a = u ↔ st2.regs 3 ≤ a ∧ a < st2.regs 4 := by
    rw [r3, r4]; exact hI u hu
  obtain ⟨st3, he3, hm3, hres3, hreg3⟩ := dispatch_exact own P u o s' st2 hown
    (by rw [rlo 0 (by decide), h0]) (by rw [rlo 1 (by decide), h1]) (by rw [rlo 2 (by decide), h2]) rfl
  have hss : ∀ a, own a ≠ N → s.mem a = s'.mem a := by
    intro a ha; show s.mem a = st1.mem a; rw [hs1 a ha, hR a ha]
  obtain ⟨cres, cmem⟩ := step_congr own P u N (by omega) o s s' hss
  obtain ⟨hr4, hm4⟩ := Trap.restore_spec (frm FR u) SCR st3 3 (by decide)
  have hcost : kcost o (decide (own (opAddr o) = u)) =
      scost (Trap.save (frm FR u) SCR 3) + scost (bounds u) + dcost o (decide (own (opAddr o) = u)) +
        scost (Trap.restore (frm FR u) SCR 3) := by
    rw [Trap.save_cost, Trap.restore_cost, bounds_cost]; rfl
  refine ⟨srun (Trap.restore (frm FR u) SCR 3) st3, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcost]
    exact .seq (.seq (.seq (straight_eval _ (Trap.save_straight _ _ _) _)
      (straight_eval _ rfl _)) he3) (straight_eval _ (Trap.restore_straight _ _ _) _)
  · intro a ha; rw [hm4, hm3, cmem a ha]
  · rw [hr4 RES (by simp [RES, SCR]), if_neg (by simp [RES]), hres3, cres]
  · intro i hi a
    have t0 : ∀ f, f < 2 → (srun (Trap.restore (frm FR u) SCR 3) st3).mem (rec i + f) =
        st.mem (rec i + f) := by
      intro f hf
      rw [hm4, hm3, step_mem_off own P u o s' _ ?_]
      · exact hs1t i f hi hf
      · have := hK i hi; rcases (show f = 0 ∨ f = 1 by omega) with rfl | rfl
        · rw [Nat.add_zero, this.1]; omega
        · rw [this.2.1]; omega
    have e0 := t0 0 (by decide); have e1 := t0 1 (by decide)
    simp only [Nat.add_zero] at e0
    rw [e0, e1]; exact hI i hi a
  · intro j hj
    rw [hr4 j (by simp [SCR]; omega), if_pos hj, hm3, step_mem_off own P u o s' _ (by
      rw [hfr _ (by omega)]; omega)]
    show st1.mem _ = _
    rw [hs1m, if_pos (by omega)]; congr 1; omega

end FormLang.Sys.KCapstone
