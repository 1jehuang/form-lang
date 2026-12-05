import FormLang.Sys.KCapstone
import FormLang.Sys.PageTable

/-!
# Kernel capstone v2: address translation and runtime handler lookup

`KCapstone` compiles one handler per tenant (`kcall FR u`, `u` static). Here
there is **one** handler, `kcall2`, shared by all tenants:

* **runtime handler lookup**: the tenant record is found from the
  current-tenant pointer `CUR` (the word the scheduler tick advances along the
  ring, `Kernel.yield`). Bounds come from `mem[CUR]` and `mem[CUR] + 1`.
* **address translation**: the user passes a *virtual* address in `r1`. The
  handler reads the tenant's page-table root from `mem[CUR] + PO` (a parallel
  kernel array) and translates with the one-level walk of `Sys/Tlb`
  (`Tlb.walk root m v = m.mem (root + v)`), after a branch-free clamp of `v` to
  `[0, VS)` (`clamp`) so a hostile `v` can never index outside the table.
  The translated physical address is what the fenced dispatcher checks.
* the trap frame is one fixed kernel area `KF` (per-CPU), since `r0..r2` are
  saved before the handler knows who is calling.

Page tables, roots and bounds are **frozen** kernel words (`Frz`): syscalls
never write them and kernel events (`KOnly2`) must not either. TLB coherence
for root switches is `PageTable.switch_sound` (the tick's fence).

Results:
* `kcall2_step`: one syscall refines `Tenancy.Spec.step` on the translated op
  `xo`, at exact cost `kcost2`, preserving `Inv2`.
* `kernel_ni2`: **noninterference with exact cost** for the shared,
  translating handler, with arbitrary kernel events interleaved.
* `kernel_total2`, `tick_kev2`.
-/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace FormLang.Sys.KCapstone2
open Isa Sys Syscall Kernel KCapstone
open FormLang.Tenancy.Spec (Op S step obs purge fence_ni)

/-! ## Translation -/

/-- Branch-free clamp: `min v (VS - 1)` for `0 < VS`, with `sub` only. -/
def clamp (VS v : Nat) : Nat := v - (v + 1 - VS)

theorem clamp_lt {VS : Nat} (h : 0 < VS) (v : Nat) : clamp VS v < VS := by
  simp only [clamp]; omega

/-- The op with its address replaced by the physical address `pa`. -/
def xop (pa : Nat) : Op → Op
  | .ld _ => .ld pa
  | .st _ v => .st pa v
  | .call _ => .call pa

@[simp] theorem opCode_xop (pa : Nat) (o : Op) : opCode (xop pa o) = opCode o := by cases o <;> rfl
@[simp] theorem opAddr_xop (pa : Nat) (o : Op) : opAddr (xop pa o) = pa := by cases o <;> rfl
@[simp] theorem opVal_xop (pa : Nat) (o : Op) : opVal (xop pa o) = opVal o := by cases o <;> rfl

/-- Tenant `u`'s op after translation through its frozen table (roots `pt`,
contents `M`): the `Tlb.walk` of the clamped virtual address. -/
def xo (M : Nat → Nat) (pt : Nat → Nat) (VS u : Nat) (o : Op) : Op :=
  xop (Tlb.walk (pt u) ⟨fun _ => 0, M⟩ (clamp VS (opAddr o))) o

/-! ## The shared handler -/

/-- Runtime lookup and translation, between trap entry and dispatch:
`SCR ← mem[CUR]` (record), `r3 ← base`, `r4 ← limit`,
`r42 ← root`, `r44 ← clamp v`, `r1 ← mem[root + r44]`. -/
def lookup (PO VS : Nat) : Stmt :=
  [ .li SCR CUR, .ld SCR SCR, .ld 3 SCR,
    .li 41 1, .add 42 SCR 41, .ld 4 42,
    .li 42 PO, .add 42 SCR 42, .ld 42 42,
    .li 43 VS, .add 44 1 41, .sub 44 44 43, .sub 44 1 44,
    .add 42 42 44, .ld 1 42 ].foldl (fun s b => .seq s (.basic b)) .skip

theorem lookup_straight (PO VS : Nat) : Straight (lookup PO VS) = true := rfl

theorem lookup_cost (PO VS : Nat) : scost (lookup PO VS) = mk 15 5 0 0 := by
  simp [lookup]; simp_cost

theorem lookup_spec (PO VS : Nat) (x : MSt) :
    (srun (lookup PO VS) x).mem = x.mem ∧
    (srun (lookup PO VS) x).regs 0 = x.regs 0 ∧
    (srun (lookup PO VS) x).regs 2 = x.regs 2 ∧
    (srun (lookup PO VS) x).regs 3 = x.mem (x.mem CUR) ∧
    (srun (lookup PO VS) x).regs 4 = x.mem (x.mem CUR + 1) ∧
    (srun (lookup PO VS) x).regs 1 = x.mem (x.mem (x.mem CUR + PO) + clamp VS (x.regs 1)) := by
  simp [lookup, srun, execB, upd, SCR, CUR, clamp]

/-- The one syscall handler for every tenant. -/
def kcall2 (KF PO VS : Nat) : Stmt :=
  .seq (.seq (.seq (Trap.save KF SCR 3) (lookup PO VS)) dispatchCode) (Trap.restore KF SCR 3)

/-- Exact cost of a syscall through the shared handler. -/
def kcost2 (o : Op) (ok : Bool) : Cost Res :=
  mk (2 * 3) 0 3 0 + mk 15 5 0 0 + dcost o ok + mk (2 * 3) 3 0 0

/-! ## Layout and invariant -/

/-- Frozen kernel words: bounds, root slots and page tables of every tenant. -/
def Frz (N PO VS : Nat) (pt : Nat → Nat) (a : Nat) : Prop :=
  ∃ i, i < N ∧ (a = rec i ∨ a = rec i + 1 ∨ a = rec i + PO ∨ (pt i ≤ a ∧ a < pt i + VS))

/-- Frozen words are kernel-owned; the trap frame is kernel-owned, not frozen,
and not `CUR`. -/
def Layout2 (N KF PO VS : Nat) (pt : Nat → Nat) (own : Nat → Nat) : Prop :=
  0 < VS ∧ (∀ a, Frz N PO VS pt a → own a = N) ∧
    ∀ j, j < 3 → own (KF + j) = N ∧ ¬ Frz N PO VS pt (KF + j) ∧ KF + j ≠ CUR

/-- Bounds describe ownership, root slots hold `pt`, tables hold `M`. -/
def Inv2 (N PO VS : Nat) (pt : Nat → Nat) (own : Nat → Nat) (M : Nat → Nat) (st : MSt) : Prop :=
  Inv N own st ∧ ∀ i, i < N → st.mem (rec i + PO) = pt i ∧
    ∀ v, v < VS → st.mem (pt i + v) = M (pt i + v)

theorem inv2_frz {N PO VS : Nat} {pt own M : Nat → Nat} {st st' : MSt}
    (h : ∀ a, Frz N PO VS pt a → st'.mem a = st.mem a) (hI : Inv2 N PO VS pt own M st) :
    Inv2 N PO VS pt own M st' := by
  obtain ⟨h1, h2⟩ := hI
  refine ⟨fun i hi a => ?_, fun i hi => ?_⟩
  · rw [h (rec i) ⟨i, hi, .inl rfl⟩, h (rec i + 1) ⟨i, hi, .inr (.inl rfl)⟩]; exact h1 i hi a
  · refine ⟨by rw [h _ ⟨i, hi, .inr (.inr (.inl rfl))⟩]; exact (h2 i hi).1, fun v hv => ?_⟩
    rw [h _ ⟨i, hi, .inr (.inr (.inr ⟨by omega, by omega⟩))⟩]; exact (h2 i hi).2 v hv

/-- **One syscall through the shared handler, exactly.** Tenant `u` is the one
`CUR` designates; it passes a virtual address; the kernel looks up its record
at runtime, translates, checks and dispatches. -/
theorem kcall2_step (N KF PO VS P : Nat) (pt own M : Nat → Nat) (hL : Layout2 N KF PO VS pt own)
    (u : Nat) (hu : u < N) (o : Op) (s : S Nat) (st : MSt) (hI : Inv2 N PO VS pt own M st)
    (hR : Rel N own s st) (hc : st.mem CUR = rec u)
    (h0 : st.regs 0 = opCode o) (h1 : st.regs 1 = opAddr o) (h2 : st.regs 2 = opVal o) :
    ∃ st', Eval (kcall2 KF PO VS) st st'
        (kcost2 (xo M pt VS u o) (decide (own (opAddr (xo M pt VS u o)) = u))) ∧
      Rel N own (step own P true u (xo M pt VS u o) s).1 st' ∧
      st'.regs RES = (step own P true u (xo M pt VS u o) s).2.1 ∧
      Inv2 N PO VS pt own M st' ∧ (∀ j, j < 3 → st'.regs j = st.regs j) ∧
      (own CUR = N → st'.mem CUR = st.mem CUR) := by
  obtain ⟨hVS, hF, hK⟩ := hL
  let o' := xo M pt VS u o
  let st1 := srun (Trap.save KF SCR 3) st
  obtain ⟨hs1r, hs1m⟩ := Trap.save_spec KF SCR st 3 (by decide)
  have hfr : ∀ a, KF ≤ a ∧ a < KF + 3 → own a = N ∧ ¬ Frz N PO VS pt a ∧ a ≠ CUR := by
    intro a ha
    have := hK (a - KF) (by omega)
    rwa [show KF + (a - KF) = a by omega] at this
  have hs1 : ∀ a, own a ≠ N → st1.mem a = st.mem a := by
    intro a ha; rw [hs1m, if_neg (fun h => ha (hfr a h).1)]
  have hs1F : ∀ a, Frz N PO VS pt a → st1.mem a = st.mem a := by
    intro a ha; rw [hs1m, if_neg (fun h => (hfr a h).2.1 ha)]
  have hs1C : st1.mem CUR = st.mem CUR := by
    rw [hs1m, if_neg (fun h => (hfr CUR h).2.2 rfl)]
  let st2 := srun (lookup PO VS) st1
  obtain ⟨hm2, q0, q2, q3, q4, q1⟩ := lookup_spec PO VS st1
  have hcl := clamp_lt hVS (opAddr o)
  have r3 : st2.regs 3 = st.mem (rec u) := by
    rw [q3, hs1C, hc, hs1F _ ⟨u, hu, .inl rfl⟩]
  have r4 : st2.regs 4 = st.mem (rec u + 1) := by
    rw [q4, hs1C, hc, hs1F _ ⟨u, hu, .inr (.inl rfl)⟩]
  have r1 : st2.regs 1 = opAddr o' := by
    rw [q1, hs1C, hc, hs1F _ ⟨u, hu, .inr (.inr (.inl rfl))⟩, (hI.2 u hu).1,
      hs1r 1 (by simp [SCR]), h1,
      hs1F _ ⟨u, hu, .inr (.inr (.inr ⟨by omega, by omega⟩))⟩, (hI.2 u hu).2 _ hcl]
    simp [o', xo, Tlb.walk]
  let s' : S Nat := ⟨st2.mem, s.c⟩
  have hown : ∀ a, own a = u ↔ st2.regs 3 ≤ a ∧ a < st2.regs 4 := by
    rw [r3, r4]; exact hI.1 u hu
  obtain ⟨st3, he3, hm3, hres3, hreg3⟩ := dispatch_exact own P u o' s' st2 hown
    (by rw [q0, hs1r 0 (by simp [SCR]), h0]; simp [o', xo])
    r1 (by rw [q2, hs1r 2 (by simp [SCR]), h2]; simp [o', xo]) rfl
  have hss : ∀ a, own a ≠ N → s.mem a = s'.mem a := by
    intro a ha; show s.mem a = st2.mem a; rw [hm2, hs1 a ha, hR a ha]
  obtain ⟨cres, cmem⟩ := step_congr own P u N (by omega) o' s s' hss
  obtain ⟨hr4, hm4⟩ := Trap.restore_spec KF SCR st3 3 (by decide)
  have hcost : kcost2 o' (decide (own (opAddr o') = u)) =
      scost (Trap.save KF SCR 3) + scost (lookup PO VS) + dcost o' (decide (own (opAddr o') = u)) +
        scost (Trap.restore KF SCR 3) := by
    rw [Trap.save_cost, Trap.restore_cost, lookup_cost]; rfl
  have hfin : ∀ a, Frz N PO VS pt a → (srun (Trap.restore KF SCR 3) st3).mem a = st.mem a := by
    intro a ha
    rw [hm4, hm3, step_mem_off own P u o' s' _ (by rw [hF a ha]; omega)]
    show st2.mem a = _; rw [hm2, hs1F a ha]
  refine ⟨srun (Trap.restore KF SCR 3) st3, ?_, ?_, ?_, inv2_frz hfin hI, ?_, fun hcN => ?_⟩
  · rw [hcost]
    exact .seq (.seq (.seq (straight_eval _ (Trap.save_straight _ _ _) _)
      (straight_eval _ (lookup_straight _ _) _)) he3) (straight_eval _ (Trap.restore_straight _ _ _) _)
  · intro a ha; rw [hm4, hm3, cmem a ha]
  · rw [hr4 RES (by simp [RES, SCR]), if_neg (by simp [RES]), hres3, cres]
  · intro j hj
    rw [hr4 j (by simp [SCR]; omega), if_pos hj, hm3, step_mem_off own P u o' s' _ (by
      rw [(hfr _ (by omega)).1]; omega)]
    show st2.mem _ = _
    rw [hm2, hs1m, if_pos (by omega)]; congr 1; omega
  · rw [hm4, hm3, step_mem_off own P u o' s' _ (by rw [hcN]; omega)]
    show st2.mem _ = _; rw [hm2, hs1C]

/-! ## Whole-kernel runs -/

/-- A kernel event touches only kernel memory and no frozen word. -/
def KOnly2 (N PO VS : Nat) (pt own : Nat → Nat) (st st' : MSt) : Prop :=
  (∀ a, own a ≠ N → st'.mem a = st.mem a) ∧ ∀ a, Frz N PO VS pt a → st'.mem a = st.mem a

/-- Runs of the shared handler: a syscall by `v` happens when `CUR` points at
`v`'s record; kernel events (ticks moving `CUR`, ...) interleave anywhere. -/
inductive Run2 (N KF PO VS : Nat) (pt own : Nat → Nat) (u : Nat) :
    List (Nat × Op) → MSt → List (Nat × Cost Res) → Prop where
  | nil (st : MSt) : Run2 N KF PO VS pt own u [] st []
  | sys {v : Nat} {o : Op} {t : List (Nat × Op)} {st st' : MSt} {c : Cost Res}
      {L : List (Nat × Cost Res)} : st.mem CUR = rec v →
      Steps (compile (kcall2 KF PO VS)) 0 (arm o st) (compile (kcall2 KF PO VS)).length st' c →
      Run2 N KF PO VS pt own u t st' L →
      Run2 N KF PO VS pt own u ((v, o) :: t) st ((if v = u then [(st'.regs RES, c)] else []) ++ L)
  | kev {t : List (Nat × Op)} {st st' : MSt} {L : List (Nat × Cost Res)} (code : Stmt)
      {c : Cost Res} :
      Steps (compile code) 0 st (compile code).length st' c → KOnly2 N PO VS pt own st st' →
      Run2 N KF PO VS pt own u t st' L → Run2 N KF PO VS pt own u t st L

/-- Translate a whole trace through the frozen tables. -/
def xlate (M pt : Nat → Nat) (VS : Nat) (t : List (Nat × Op)) : List (Nat × Op) :=
  t.map (fun p => (p.1, xo M pt VS p.1 p.2))

/-- Spec observations of a (physical) trace with cost function `kcost2`. -/
def obs2 (own : Nat → Nat) (P u : Nat) : List (Nat × Op) → S Nat → List (Nat × Cost Res)
  | [], _ => []
  | (v, o) :: t, s =>
    (if v = u then [((step own P true v o s).2.1, kcost2 o (decide (own (opAddr o) = v)))] else []) ++
      obs2 own P u t (step own P true v o s).1

theorem run_obs2 (N KF PO VS P : Nat) (pt own M : Nat → Nat) (hL : Layout2 N KF PO VS pt own)
    (u : Nat) {t : List (Nat × Op)} {st : MSt} {L : List (Nat × Cost Res)}
    (hr : Run2 N KF PO VS pt own u t st L) :
    ∀ s, Users N t → Inv2 N PO VS pt own M st → Rel N own s st →
      L = obs2 own P u (xlate M pt VS t) s := by
  induction hr with
  | nil => intro _ _ _ _; rfl
  | @sys v o t st st' c L hc hs _ ih =>
    intro s hU hI hR
    have hv : v < N := hU (v, o) (List.mem_cons_self ..)
    obtain ⟨st'', he, hR', hres, hI', -, -⟩ := kcall2_step N KF PO VS P pt own M hL v hv o s (arm o st)
      hI hR hc (by simp [arm, upd]) (by simp [arm, upd]) (by simp [arm, upd])
    obtain ⟨e1, e2⟩ := Steps.det (fetch_end _) hs (compile_run he)
    subst e1; subst e2
    simp only [xlate, List.map_cons, obs2]; rw [hres]
    congr 1
    exact ih _ (fun p hp => hU p (List.mem_cons_of_mem _ hp)) hI' hR'
  | kev _ _ hk _ ih =>
    intro s hU hI hR
    exact ih s hU (inv2_frz hk.2 hI) (fun a ha => by rw [hk.1 a ha, hR a ha])

/-- **Totality.** While `CUR` designates tenant `v` (kernel-owned `CUR`, which
syscalls never write), the shared handler runs every trace of `v`'s syscalls. -/
theorem kernel_total2 (N KF PO VS P : Nat) (pt own M : Nat → Nat) (hL : Layout2 N KF PO VS pt own)
    (u v : Nat) (hv : v < N) (hcur : own CUR = N) : ∀ (t : List (Nat × Op)) (st : MSt) (s : S Nat),
      (∀ p, p ∈ t → p.1 = v) → st.mem CUR = rec v →
      Inv2 N PO VS pt own M st → Rel N own s st → ∃ L, Run2 N KF PO VS pt own u t st L
  | [], st, _, _, _, _, _ => ⟨[], .nil st⟩
  | (w, o) :: t, st, s, hT, hc, hI, hR => by
    have hw : w = v := hT _ (List.mem_cons_self ..)
    subst hw
    obtain ⟨st', he, hR', -, hI', -, hC⟩ := kcall2_step N KF PO VS P pt own M hL w hv o s (arm o st)
      hI hR hc (by simp [arm, upd]) (by simp [arm, upd]) (by simp [arm, upd])
    obtain ⟨L, hL'⟩ := kernel_total2 N KF PO VS P pt own M hL u w hv hcur t st' _
      (fun p hp => hT p (List.mem_cons_of_mem _ hp)) (by rw [hC hcur]; exact hc) hI' hR'
    exact ⟨_, .sys hc (compile_run he) hL'⟩

theorem obs2_fst (own : Nat → Nat) (P u : Nat) : ∀ t s,
    (obs2 own P u t s).map Prod.fst = (obs own P true u t s).map Prod.fst
  | [], _ => rfl
  | (v, o) :: t, s => by
    simp only [obs2, obs, List.map_append, obs2_fst own P u t]
    split <;> rfl

theorem obs2_snd (own : Nat → Nat) (P u : Nat) : ∀ t s,
    (obs2 own P u t s).map Prod.snd =
      (purge u t).map (fun p => kcost2 p.2 (decide (own (opAddr p.2) = u)))
  | [], _ => rfl
  | (v, o) :: t, s => by
    simp only [obs2, purge, List.filter_cons, List.map_append, obs2_snd own P u t]
    by_cases h : v = u
    · subst h; simp [purge]
    · simp [h, purge]

theorem obs2_ni (own : Nat → Nat) (P u : Nat) (t : List (Nat × Op)) (s : S Nat) :
    obs2 own P u t s = obs2 own P u (purge u t) s :=
  list_eq_of_maps (by rw [obs2_fst, obs2_fst, fence_ni own P u t s])
    (by rw [obs2_snd, obs2_snd, purge_purge])

theorem purge_xlate (M pt : Nat → Nat) (VS u : Nat) (t : List (Nat × Op)) :
    purge u (xlate M pt VS t) = xlate M pt VS (purge u t) := by
  induction t with
  | nil => rfl
  | cons p t ih =>
    simp only [xlate, List.map_cons, purge, List.filter_cons] at ih ⊢
    split <;> simp_all

/-- **Kernel noninterference with exact cost, shared translating handler.**
Any run of `kcall2` (runtime record lookup from `CUR`, page-table translation,
fenced dispatch) on a trace by tenants `< N`, with any kernel events
interleaved, gives tenant `u` the same observations (results and exact ISA
costs) as any run on `u`'s syscalls alone. -/
theorem kernel_ni2 (N KF PO VS P : Nat) (pt own : Nat → Nat) (hL : Layout2 N KF PO VS pt own)
    (u : Nat) (t : List (Nat × Op)) (st : MSt) (hU : Users N t)
    (hI : Inv2 N PO VS pt own st.mem st)
    {L L' : List (Nat × Cost Res)}
    (h : Run2 N KF PO VS pt own u t st L) (h' : Run2 N KF PO VS pt own u (purge u t) st L') :
    L = L' := by
  let s0 : S Nat := ⟨st.mem, fun _ _ => false⟩
  have hR : Rel N own s0 st := fun _ _ => rfl
  rw [run_obs2 N KF PO VS P pt own st.mem hL u h s0 hU hI hR,
    run_obs2 N KF PO VS P pt own st.mem hL u h' s0 (fun p hp => hU p (List.mem_filter.1 hp).1) hI hR,
    obs2_ni own P u (xlate _ _ _ t), purge_xlate]

/-- What `u` observes: exact costs of its own translated syscalls. -/
theorem kernel_obs2 (N KF PO VS P : Nat) (pt own : Nat → Nat) (hL : Layout2 N KF PO VS pt own)
    (u : Nat) (t : List (Nat × Op)) (st : MSt) (hU : Users N t)
    (hI : Inv2 N PO VS pt own st.mem st) {L : List (Nat × Cost Res)}
    (h : Run2 N KF PO VS pt own u t st L) :
    L.map Prod.snd = (purge u (xlate st.mem pt VS t)).map
      (fun p => kcost2 p.2 (decide (own (opAddr p.2) = u))) := by
  rw [run_obs2 N KF PO VS P pt own st.mem hL u h ⟨st.mem, fun _ _ => false⟩ hU hI (fun _ _ => rfl),
    obs2_snd]

/-! ## The scheduler tick is a v2 kernel event -/

/-- The tick (`yield` advancing `CUR`, fenced context switch) writes only `CUR`
and the frame `[a, a+k)`; if those are kernel-owned and not frozen it is a
`KOnly2` event. -/
theorem tick_kev2 (N PO VS : Nat) (pt own : Nat → Nat) (a b k : Nat) (hk : k ≤ SCR)
    (hcur : own CUR = N) (hcF : ¬ Frz N PO VS pt CUR)
    (ha : ∀ j, j < k → own (a + j) = N ∧ ¬ Frz N PO VS pt (a + j)) (st : MSt) :
    Steps (compile (tick a b k)) 0 st (compile (tick a b k)).length (srun (tick a b k) st)
        (mk 6 2 1 0 0 + mk (4 * k + 1) k k 0 1) ∧
      KOnly2 N PO VS pt own st (srun (tick a b k) st) := by
  obtain ⟨-, -, y3, -⟩ := yield_spec st
  have key : ∀ m, m ≠ CUR → ¬ (a ≤ m ∧ m < a + k) → (srun (tick a b k) st).mem m = st.mem m := by
    intro m hc hf
    show (srun (Trap.switch a b SCR k) (srun (gen yield) st)).mem m = _
    rw [switch_mem a b SCR k hk, if_neg hf, y3 m hc]
  have inF : ∀ m, a ≤ m ∧ m < a + k → own m = N ∧ ¬ Frz N PO VS pt m := by
    intro m h; have := ha (m - a) (by omega); rwa [show a + (m - a) = m by omega] at this
  refine ⟨tick_cost a b k ▸ compile_run (straight_eval _ (tick_straight a b k) st), ?_, ?_⟩
  · intro m hm; exact key m (fun e => hm (e ▸ hcur)) (fun h => hm (inF m h).1)
  · intro m hm; exact key m (fun e => hcF (e ▸ hm)) (fun h => (inF m h).2 hm)

end FormLang.Sys.KCapstone2
