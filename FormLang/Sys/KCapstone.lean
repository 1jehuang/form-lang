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

Address translation is not modelled here: tenants are isolated by the
bounds check against the table. The page-table side (`PageTable.switch_sound`,
`Tlb.fence_necessary`) is what the tick's fence discharges.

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


/-! ## Whole-kernel runs on the ISA image -/

/-- A kernel event touches only kernel memory and keeps every tenant's bounds. -/
def KOnly (N : Nat) (own : Nat → Nat) (st st' : MSt) : Prop :=
  (∀ a, own a ≠ N → st'.mem a = st.mem a) ∧
    ∀ i, i < N → st'.mem (rec i) = st.mem (rec i) ∧ st'.mem (rec i + 1) = st.mem (rec i + 1)

/-- A run of the compiled kernel on a trace of syscalls `(tenant, op)`, with
arbitrary kernel events (any compiled code satisfying `KOnly`) interleaved
anywhere. `L` collects tenant `u`'s observations: the result register and the
exact ISA cost of each of its own syscalls. -/
inductive Run (N FR : Nat) (own : Nat → Nat) (u : Nat) :
    List (Nat × Op) → MSt → List (Nat × Cost Res) → Prop where
  | nil (st : MSt) : Run N FR own u [] st []
  | sys {v : Nat} {o : Op} {t : List (Nat × Op)} {st st' : MSt} {c : Cost Res}
      {L : List (Nat × Cost Res)} :
      Steps (compile (kcall FR v)) 0 (arm o st) (compile (kcall FR v)).length st' c →
      Run N FR own u t st' L →
      Run N FR own u ((v, o) :: t) st ((if v = u then [(st'.regs RES, c)] else []) ++ L)
  | kev {t : List (Nat × Op)} {st st' : MSt} {L : List (Nat × Cost Res)} (code : Stmt)
      {c : Cost Res} :
      Steps (compile code) 0 st (compile code).length st' c → KOnly N own st st' →
      Run N FR own u t st' L → Run N FR own u t st L

/-- The spec-level observation: results from `Tenancy.Spec.step`, exact costs `kcost`. -/
def obsK (own : Nat → Nat) (P u : Nat) : List (Nat × Op) → S Nat → List (Nat × Cost Res)
  | [], _ => []
  | (v, o) :: t, s =>
    (if v = u then [((step own P true v o s).2.1, kcost o (decide (own (opAddr o) = v)))] else []) ++
      obsK own P u t (step own P true v o s).1

def Users (N : Nat) (t : List (Nat × Op)) : Prop := ∀ p, p ∈ t → p.1 < N

/-- Every kernel run computes exactly the spec observations. -/
theorem run_obs (N FR P : Nat) (own : Nat → Nat) (hL : Layout N FR own) (u : Nat)
    {t : List (Nat × Op)} {st : MSt} {L : List (Nat × Cost Res)} (hr : Run N FR own u t st L) :
    ∀ s, Users N t → Inv N own st → Rel N own s st → L = obsK own P u t s := by
  induction hr with
  | nil => intro _ _ _ _; rfl
  | @sys v o t st st' c L hs _ ih =>
    intro s hU hI hR
    have hv : v < N := hU (v, o) (List.mem_cons_self ..)
    obtain ⟨st'', he, hR', hres, hI', -⟩ := kcall_step N FR P own hL v hv o s (arm o st) hI hR
      (by simp [arm, upd]) (by simp [arm, upd]) (by simp [arm, upd])
    obtain ⟨e1, e2⟩ := Steps.det (fetch_end _) hs (compile_run he)
    subst e1; subst e2
    simp only [obsK]; rw [hres]
    congr 1
    exact ih _ (fun p hp => hU p (List.mem_cons_of_mem _ hp)) hI' hR'
  | kev _ _ hk _ ih =>
    intro s hU hI hR
    obtain ⟨hk1, hk2⟩ := hk
    refine ih s hU (fun i hi a => ?_) (fun a ha => by rw [hk1 a ha, hR a ha])
    rw [(hk2 i hi).1, (hk2 i hi).2]; exact hI i hi a

/-- **Totality.** The kernel runs every trace of user syscalls. -/
theorem kernel_total (N FR P : Nat) (own : Nat → Nat) (hL : Layout N FR own) (u : Nat) :
    ∀ (t : List (Nat × Op)) (st : MSt) (s : S Nat), Users N t → Inv N own st → Rel N own s st →
      ∃ L, Run N FR own u t st L
  | [], st, _, _, _, _ => ⟨[], .nil st⟩
  | (v, o) :: t, st, s, hU, hI, hR => by
    obtain ⟨st', he, hR', -, hI', -⟩ := kcall_step N FR P own hL v (hU _ (List.mem_cons_self ..))
      o s (arm o st) hI hR (by simp [arm, upd]) (by simp [arm, upd]) (by simp [arm, upd])
    obtain ⟨L, hL'⟩ := kernel_total N FR P own hL u t st' _
      (fun p hp => hU p (List.mem_cons_of_mem _ hp)) hI' hR'
    exact ⟨_, .sys (compile_run he) hL'⟩

theorem obsK_fst (own : Nat → Nat) (P u : Nat) : ∀ t s,
    (obsK own P u t s).map Prod.fst = (obs own P true u t s).map Prod.fst
  | [], _ => rfl
  | (v, o) :: t, s => by
    simp only [obsK, obs, List.map_append, obsK_fst own P u t]
    split <;> rfl

theorem obsK_snd (own : Nat → Nat) (P u : Nat) : ∀ t s,
    (obsK own P u t s).map Prod.snd =
      (purge u t).map (fun p => kcost p.2 (decide (own (opAddr p.2) = u)))
  | [], _ => rfl
  | (v, o) :: t, s => by
    simp only [obsK, purge, List.filter_cons, List.map_append, obsK_snd own P u t]
    by_cases h : v = u
    · subst h; simp [purge]
    · simp [h, purge]

theorem purge_purge (u : Nat) (t : List (Nat × Op)) : purge u (purge u t) = purge u t := by
  simp [purge, List.filter_filter]

theorem list_eq_of_maps {L L' : List (Nat × Cost Res)} (h1 : L.map Prod.fst = L'.map Prod.fst)
    (h2 : L.map Prod.snd = L'.map Prod.snd) : L = L' := by
  rw [← List.zip_unzip L, ← List.zip_unzip L', List.unzip_fst, List.unzip_snd, List.unzip_fst,
    List.unzip_snd, h1, h2]

/-- **Spec-level NI with exact cost**, from `Tenancy.Spec.fence_ni`. -/
theorem obsK_ni (own : Nat → Nat) (P u : Nat) (t : List (Nat × Op)) (s : S Nat) :
    obsK own P u t s = obsK own P u (purge u t) s :=
  list_eq_of_maps (by rw [obsK_fst, obsK_fst, fence_ni own P u t s])
    (by rw [obsK_snd, obsK_snd, purge_purge])

/-- **Kernel noninterference with exact cost, on the ISA image.** Run the
compiled kernel on any trace of syscalls by tenants `< N`, with any kernel
events interleaved; tenant `u` observes (results, exact costs) `L`. Run it on
`u`'s syscalls alone, with or without kernel events, observing `L'`. Then
`L = L'`: neither other tenants nor the kernel's own activity can influence
anything `u` sees, including timing. -/
theorem kernel_ni (N FR P : Nat) (own : Nat → Nat) (hL : Layout N FR own) (u : Nat)
    (t : List (Nat × Op)) (st : MSt) (hU : Users N t) (hI : Inv N own st)
    {L L' : List (Nat × Cost Res)}
    (h : Run N FR own u t st L) (h' : Run N FR own u (purge u t) st L') : L = L' := by
  let s0 : S Nat := ⟨st.mem, fun _ _ => false⟩
  have hR : Rel N own s0 st := fun _ _ => rfl
  rw [run_obs N FR P own hL u h s0 hU hI hR,
    run_obs N FR P own hL u h' s0 (fun p hp => hU p (List.mem_filter.1 hp).1) hI hR]
  exact obsK_ni own P u t s0

/-- And what `u` observes is exactly its spec results with exact syscall costs. -/
theorem kernel_obs (N FR P : Nat) (own : Nat → Nat) (hL : Layout N FR own) (u : Nat)
    (t : List (Nat × Op)) (st : MSt) (hU : Users N t) (hI : Inv N own st)
    {L : List (Nat × Cost Res)} (h : Run N FR own u t st L) :
    L.map Prod.snd = (purge u t).map (fun p => kcost p.2 (decide (own (opAddr p.2) = u))) := by
  rw [run_obs N FR P own hL u h ⟨st.mem, fun _ _ => false⟩ hU hI (fun _ _ => rfl), obsK_snd]


/-! ## Kernel events: scheduler tick, allocation, freeze -/

theorem switch_mem (a b S k : Nat) (hk : k ≤ S) (x : MSt) (m : Nat) :
    (srun (Trap.switch a b S k) x).mem m = if a ≤ m ∧ m < a + k then x.regs (m - a) else x.mem m := by
  simp only [Trap.switch, srun]
  rw [(Trap.restore_spec b S _ k hk).2]
  exact (Trap.save_spec a S x k hk).2 m

/-- Scheduler tick: advance `CUR` round-robin (`Kernel.yield`), then switch
context from frame `a` to frame `b` through the TLB fence (`Trap.switch`). -/
def tick (a b k : Nat) : Stmt := .seq (gen yield) (Trap.switch a b SCR k)

theorem tick_straight (a b k : Nat) : Straight (tick a b k) = true := by
  show (Straight (gen yield) && Straight (Trap.switch a b SCR k)) = true
  rw [Trap.switch_straight]; rfl

theorem tick_cost (a b k : Nat) : scost (tick a b k) = mk 6 2 1 0 0 + mk (4 * k + 1) k k 0 1 := by
  show scost (gen yield) + scost (Trap.switch a b SCR k) = _
  rw [Trap.switch_cost, show scost (gen yield) = mk 6 2 1 0 0 from yield_cost]

/-- **The tick is a kernel event**, with exact ISA cost, and it advances `CUR`
along the ring (`Kernel.yield_ring` gives fairness). -/
theorem tick_kev (N : Nat) (own : Nat → Nat) (a b k : Nat) (hk : k ≤ SCR) (hcur : own CUR = N)
    (ha : ∀ j, j < k → own (a + j) = N) (hab : rec N ≤ a) (st : MSt) :
    Steps (compile (tick a b k)) 0 st (compile (tick a b k)).length (srun (tick a b k) st)
        (mk 6 2 1 0 0 + mk (4 * k + 1) k k 0 1) ∧
      KOnly N own st (srun (tick a b k) st) ∧
      (srun (tick a b k) st).mem CUR = st.mem (st.mem CUR + 3) := by
  obtain ⟨y1, -, y3, -⟩ := yield_spec st
  have hm : ∀ m, m < a → m ≠ CUR → (srun (tick a b k) st).mem m = st.mem m := by
    intro m hm hc
    show (srun (Trap.switch a b SCR k) (srun (gen yield) st)).mem m = _
    rw [switch_mem a b SCR k hk, if_neg (by omega), y3 m hc]
  have hown : ∀ m, own m ≠ N → (srun (tick a b k) st).mem m = st.mem m := by
    intro m hm'
    show (srun (Trap.switch a b SCR k) (srun (gen yield) st)).mem m = _
    rw [switch_mem a b SCR k hk, if_neg, y3 m (fun e => hm' (e ▸ hcur))]
    intro h; apply hm'; have := ha (m - a) (by omega); rwa [show a + (m - a) = m by omega] at this
  refine ⟨tick_cost a b k ▸ compile_run (straight_eval _ (tick_straight a b k) st), ⟨hown, ?_⟩, ?_⟩
  · intro i hi
    simp only [rec, TT] at hab
    exact ⟨hm _ (by simp only [rec, TT]; omega) (by simp only [rec, TT, CUR]; omega),
      hm _ (by simp only [rec, TT]; omega) (by simp only [rec, TT, CUR]; omega)⟩
  · show (srun (Trap.switch a b SCR k) (srun (gen yield) st)).mem CUR = _
    rw [switch_mem a b SCR k hk, if_neg (by simp only [rec, TT, CUR] at hab ⊢; omega), y1]

/-- **Allocation is a kernel event**: `tAlloc` for tenant `i` bumps its
kernel-owned heap pointer `rec i + 2` only, at exact cost `mk 6 1 1 0 0`. -/
theorem alloc_kev (N : Nat) (own : Nat → Nat) (n i : Nat) (hhp : own (rec i + 2) = N)
    (st : MSt) (hr : st.regs 0 = rec i) :
    Steps (compile (gen (tAlloc n))) 0 st (compile (gen (tAlloc n))).length
        (srun (gen (tAlloc n)) st) (mk 6 1 1 0 0) ∧
      KOnly N own st (srun (gen (tAlloc n)) st) ∧
      (srun (gen (tAlloc n)) st).regs 18 = st.mem (rec i + 2) := by
  obtain ⟨h18, -, hm, hs⟩ := tAlloc_spec n st
  rw [hr] at h18 hm
  refine ⟨hs, ⟨fun a ha => hm a (fun e => ha (e ▸ hhp)), fun j _ => ⟨hm _ ?_, hm _ ?_⟩⟩, h18⟩ <;>
    simp only [rec, TT] <;> omega

/-- **Freeze is a kernel event**: snapshotting `[b, b+n)` into a kernel-owned
area `[s, s+n)` above the table writes only that area, at exact cost
`bulkCost n` on the ISA. -/
theorem freeze_kev (N : Nat) (own : Nat → Nat) (st : MSt) (s b n : Nat) (h0 : st.regs 0 = s)
    (h1 : st.regs 1 = b) (h2 : st.regs 2 = n) (hd : KSnapshot.Disj b s n)
    (hs : ∀ j, s ≤ j → j < s + n → own j = N) (hsN : rec N ≤ s) :
    ∃ st', Steps (compile (gen KSnapshot.freeze)) 0 st (compile (gen KSnapshot.freeze)).length st'
        (Examples.bulkCost n) ∧ KOnly N own st st' ∧ ∀ k, k < n → st'.mem (s + k) = st.mem (b + k) := by
  obtain ⟨st', he, hc, ho⟩ := KSnapshot.freeze_spec st s b n h0 h1 h2 hd
  refine ⟨st', sys_correct _ he, ⟨fun a ha => ho a (fun h => ha (hs a h.1 h.2)),
    fun i hi => ⟨ho _ ?_, ho _ ?_⟩⟩, hc⟩ <;> simp only [rec, TT] at hsN ⊢ <;> omega


abbrev rec_2 : Nat := rec 2

/-! ## The hypotheses are satisfiable: a two-tenant instance -/

/-- Tenant 0 owns `[100, 200)`, tenant 1 owns `[200, 300)`, the kernel the rest. -/
def own2 (a : Nat) : Nat := if 100 ≤ a ∧ a < 200 then 0 else if 200 ≤ a ∧ a < 300 then 1 else 2

example : Layout 2 rec_2 own2 := by
  refine ⟨Nat.le_refl _, fun i hi => ?_⟩
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
    refine ⟨by decide, by decide, fun j hj => ?_⟩ <;>
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;> decide

end FormLang.Sys.KCapstone
