import Std

/-!
# G15: speculation barriers in the cost/security model

Kernel need (framekernel gap G15): `nospec` and `mitigation` place `LFENCE`,
`VERW` and IBPB (`WRMSR IA32_PRED_CMD`). Architecturally they are no-ops; their
purpose is microarchitectural. A purely functional semantics cannot say why
they are there, so it cannot prove that they are placed correctly.

Specification sources (only these behaviors are fixed; everything else is a
world parameter and every guarantee is proved for every allowed world):

* `LFENCE` (Intel SDM Vol. 2A, Order No. 325462 rev. 084+): later
  instructions do not begin execution, even speculatively, until `LFENCE`
  completes. Here: a bounds-checked load with a fence between check and load
  makes no transient access (`chk … true`).
* `VERW` with `MD_CLEAR` enumerated (CPUID.(EAX=7,ECX=0):EDX[10]; Intel
  "Deep Dive: Intel Analysis of Microarchitectural Data Sampling"): overwrites
  the affected buffers. Without `MD_CLEAR` its buffer effect is unconstrained
  (`World.verwRaw`, arbitrary).
* IBPB (`IA32_PRED_CMD` bit 0, CPUID.(EAX=7,ECX=0):EDX[26]; Intel "Speculative
  Execution Side Channel Mitigations"): indirect branches executed before the
  barrier cannot control predicted targets after it. Here: predictor cleared.

Model. Kernel memory is fixed during the kernel run; the attacker is the user
who resumes afterwards and observes the microarchitectural state: buffer
contents (MDS sampling), cache lines (probe), and predictor state. `pub`
marks addresses whose values the user may know. Whether the CPU speculates
past a bounds check (`v1`) or follows a predicted indirect target (`v2`) is a
world choice, so both behaviors are covered.

This is a cost/security model, not a timing model: barrier cost is a resource
count (`bcost`), never cycles.

Results (proved):

* `arch_erase`: removing every barrier does not change the architectural load
  trace, in every world: barriers are functional no-ops.
* `ni_exit_verw`: for every world with `MD_CLEAR`, every kernel program that is
  `Guarded` (each unfenced bounds-check miss and each predicted indirect
  target reads only public data) followed by `VERW` is noninterfering: the
  user's observation does not depend on secret memory.
* `ibpb_guards`: after IBPB, a single indirect call meets the guard whatever
  the user trained.
* Necessity, each over all allowed worlds or with a concrete world:
  `mds_leak` (no `VERW`), `verw_needs_md_clear` (no `MD_CLEAR`, `verwRaw = id`),
  `v1_leak` (unfenced check), `v2_leak` (no IBPB).
* Lower bounds over **every** program: `verw_necessary` (a `VERW`-free suffix
  cannot hide a buffer difference), `ibpb_necessary` (an IBPB-free prefix
  without an indirect call at the site keeps the user's training). Hence
  `exit_cost_lb`: every exit sequence that hides buffer state costs at least
  one `VERW`.
-/

set_option linter.deprecated false

namespace FormLang.Experiments.X86Spec

def upd {α : Type} (f : Nat → α) (k : Nat) (v : α) : Nat → α := fun j => if j = k then v else f j

def touch (c : Nat → Bool) (a : Nat) : Nat → Bool := upd c a true

/-- Probe-array base used by dependent loads (`array2[array1[x]]`). -/
def P : Nat := 0x10000

structure M where
  mem : Nat → Nat
  buf : List Nat
  cache : Nat → Bool
  bp : Nat → Option Nat

structure World where
  v1 : Bool
  v2 : Bool
  mdClear : Bool
  verwRaw : List Nat → List Nat

/-- Kernel instructions. `chk i n b f`: if `i < n` load `b+i` and then the
probe line `P + mem (b+i)`; `f` = `LFENCE` between check and load. `ind s t`:
indirect branch at site `s` to target `t`. -/
inductive KI where
  | ld (a : Nat)
  | chk (i n b : Nat) (fenced : Bool)
  | ind (site tgt : Nat)
  | verw
  | ibpb
  deriving DecidableEq

def kstep (W : World) : KI → M → M
  | .ld a, m => { m with buf := m.mem a :: m.buf, cache := touch m.cache a }
  | .chk i n b f, m =>
      if i < n then
        { m with buf := m.mem (b + i) :: m.buf,
                 cache := touch (touch m.cache (b + i)) (P + m.mem (b + i)) }
      else if W.v1 = true ∧ f = false then { m with cache := touch m.cache (P + m.mem (b + i)) }
      else m
  | .ind s t, m =>
      let m' := match m.bp s with
        | some g => if W.v2 = true ∧ g ≠ t then { m with cache := touch m.cache (P + m.mem g) } else m
        | none => m
      { m' with bp := upd m.bp s (some t) }
  | .verw, m => if W.mdClear = true then { m with buf := [] } else { m with buf := W.verwRaw m.buf }
  | .ibpb, m => { m with bp := fun _ => none }

def run (W : World) : List KI → M → M
  | [], m => m
  | i :: is, m => run W is (kstep W i m)

theorem run_append (W : World) (p q : List KI) (m : M) : run W (p ++ q) m = run W q (run W p m) := by
  induction p generalizing m with
  | nil => rfl
  | cons i is ih => exact ih _

theorem kstep_mem (W : World) (i : KI) (m : M) : (kstep W i m).mem = m.mem := by
  cases i <;> simp only [kstep] <;> (try split) <;> (try split) <;> rfl

/-! ## Barriers are functional no-ops -/

/-- Architectural load results. -/
def atrace (m : Nat → Nat) : List KI → List Nat
  | [] => []
  | .ld a :: is => m a :: atrace m is
  | .chk i n b _ :: is => (if i < n then [m (b + i), m (P + m (b + i))] else []) ++ atrace m is
  | _ :: is => atrace m is

def isBarrier : KI → Bool
  | .verw => true
  | .ibpb => true
  | _ => false

def unfence : KI → KI
  | .chk i n b _ => .chk i n b false
  | k => k

def erase (p : List KI) : List KI := (p.filter (fun k => !isBarrier k)).map unfence

theorem arch_erase (m : Nat → Nat) (p : List KI) : atrace m (erase p) = atrace m p := by
  induction p with
  | nil => rfl
  | cons k is ih =>
    cases k <;> simp [erase, isBarrier, unfence, atrace] at ih ⊢ <;> simp [ih]

def cnt (f : KI → Nat) : List KI → Nat
  | [] => 0
  | k :: is => f k + cnt f is

theorem cnt_append (f : KI → Nat) (p q : List KI) : cnt f (p ++ q) = cnt f p + cnt f q := by
  induction p with
  | nil => simp [cnt]
  | cons k is ih => simp [cnt, ih]; omega

def verwC : KI → Nat | .verw => 1 | _ => 0
def ibpbC : KI → Nat | .ibpb => 1 | _ => 0
def fenceC : KI → Nat | .chk _ _ _ true => 1 | _ => 0

/-- Barrier cost as resource counts: (`VERW`, IBPB, `LFENCE`). -/
def bcost (p : List KI) : Nat × Nat × Nat := (cnt verwC p, cnt ibpbC p, cnt fenceC p)

/-! ## Noninterference with barriers -/

/-- Low equivalence: same public memory, same cache and predictor state.
Buffers are not constrained. -/
def Lo (pub : Nat → Bool) (m1 m2 : M) : Prop :=
  (∀ a, pub a = true → m1.mem a = m2.mem a) ∧ m1.cache = m2.cache ∧ m1.bp = m2.bp

/-- The guard a step must meet so that its microarchitectural effect depends
only on public data. -/
def okStep (W : World) (pub : Nat → Bool) : KI → M → Prop
  | .chk i n b f, _ => (i < n → pub (b + i) = true) ∧
      (¬ i < n → W.v1 = true → f = false → pub (b + i) = true)
  | .ind s t, m => ∀ g, m.bp s = some g → W.v2 = true → g ≠ t → pub g = true
  | _, _ => True

def Guarded (W : World) (pub : Nat → Bool) : List KI → M → Prop
  | [], _ => True
  | i :: is, m => okStep W pub i m ∧ Guarded W pub is (kstep W i m)

theorem lo_step (W : World) (pub : Nat → Bool) (i : KI) (m1 m2 : M)
    (h : Lo pub m1 m2) (ok : okStep W pub i m1) : Lo pub (kstep W i m1) (kstep W i m2) := by
  obtain ⟨hm, hc, hb⟩ := h
  refine ⟨by rw [kstep_mem, kstep_mem]; exact hm, ?_, ?_⟩
  · cases i with
    | ld a => simp [kstep, hc]
    | chk i n b f =>
      obtain ⟨o1, o2⟩ := ok
      by_cases hi : i < n
      · simp [kstep, hi, hc, hm _ (o1 hi)]
      · by_cases hv : W.v1 = true ∧ f = false
        · simp [kstep, hi, hv, hc, hm _ (o2 hi hv.1 hv.2)]
        · simp only [kstep, hi, hv, if_false]; exact hc
    | ind s t =>
      simp only [kstep]
      rw [← hb]
      cases hg : m1.bp s with
      | none => exact hc
      | some g =>
        simp only
        by_cases hv : W.v2 = true ∧ g ≠ t
        · simp [hv, hc, hm g (ok g hg hv.1 hv.2)]
        · simp only [hv, if_false]; exact hc
    | verw => simp only [kstep]; split <;> exact hc
    | ibpb => exact hc
  · cases i with
    | ind s t =>
      simp only [kstep]
      rw [← hb]
    | ld => exact hb
    | chk i n b f => simp only [kstep]; split; exact hb; split <;> exact hb
    | verw => simp only [kstep]; split <;> exact hb
    | ibpb => rfl

theorem lo_run (W : World) (pub : Nat → Bool) (p : List KI) (m1 m2 : M)
    (h : Lo pub m1 m2) (g : Guarded W pub p m1) : Lo pub (run W p m1) (run W p m2) := by
  induction p generalizing m1 m2 with
  | nil => exact h
  | cons i is ih => exact ih _ _ (lo_step W pub i m1 m2 h g.1) g.2

/-- What the user observes on return. -/
def obs (m : M) : List Nat × (Nat → Bool) × (Nat → Option Nat) := (m.buf, m.cache, m.bp)

/-- **Noninterference with an exit `VERW`.** In every world with `MD_CLEAR`,
a guarded kernel program followed by `VERW` gives the user the same
observation for any two memories that agree on public addresses, starting
from the same cache and predictor state (buffers may differ). -/
theorem ni_exit_verw (W : World) (hmd : W.mdClear = true) (pub : Nat → Bool) (p : List KI)
    (m1 m2 : M) (h : Lo pub m1 m2) (g : Guarded W pub p m1) :
    obs (run W (p ++ [.verw]) m1) = obs (run W (p ++ [.verw]) m2) := by
  obtain ⟨-, hc, hb⟩ := lo_run W pub p m1 m2 h g
  simp [run_append, run, kstep, hmd, obs, hc, hb]

/-- **IBPB discharges the predictor guard.** After IBPB, an indirect call
meets its guard, whatever the user trained before entry. -/
theorem ibpb_guards (W : World) (pub : Nat → Bool) (s t : Nat) (m : M) :
    Guarded W pub [.ibpb, .ind s t] m := by
  refine ⟨trivial, ?_, trivial⟩
  intro g hg; simp [kstep] at hg

/-! ## Necessity (counterexamples) -/

def lowPub : Nat → Bool := fun a => decide (a ≠ 5)

/-- Two memories that differ only at the secret address 5. -/
def mA : M := ⟨fun a => if a = 5 then 1 else 0, [], fun _ => false, fun _ => none⟩
def mB : M := ⟨fun a => if a = 5 then 2 else 0, [], fun _ => false, fun _ => none⟩

theorem lo_AB : Lo lowPub mA mB := by
  refine ⟨fun a ha => ?_, rfl, rfl⟩
  have : a ≠ 5 := by simpa [lowPub] using ha
  simp [mA, mB, this]

def anyMd : World := ⟨true, true, true, id⟩
def noMd : World := ⟨true, true, false, id⟩

/-- **MDS leak without `VERW`**, in every world: the secret stays in the
buffer. -/
theorem mds_leak (W : World) : (run W [.ld 5] mA).buf ≠ (run W [.ld 5] mB).buf := by
  simp [run, kstep, mA, mB]

/-- **`VERW` needs `MD_CLEAR`**: in the allowed world where `VERW` leaves the
buffers alone, the exit `VERW` does not help. -/
theorem verw_needs_md_clear :
    (run noMd [.ld 5, .verw] mA).buf ≠ (run noMd [.ld 5, .verw] mB).buf := by
  simp [run, kstep, noMd, mA, mB]

/-- **Spectre v1 without `LFENCE`**: an out-of-bounds check on a speculating
world touches a probe line chosen by the secret; the fenced form does not. -/
theorem v1_leak :
    (run anyMd [.chk 5 0 0 false] mA).cache ≠ (run anyMd [.chk 5 0 0 false] mB).cache ∧
      (run anyMd [.chk 5 0 0 true] mA).cache = (run anyMd [.chk 5 0 0 true] mB).cache := by
  refine ⟨fun h => ?_, rfl⟩
  have := congrFun h (P + 1)
  simp [run, kstep, anyMd, mA, mB, touch, upd, P] at this

/-- User-trained predictor: site 7 predicts the gadget at address 5. -/
def trained (m : M) : M := { m with bp := upd m.bp 7 (some 5) }

/-- **Spectre v2 without IBPB**: the kernel's indirect call at site 7 runs the
gadget transiently and touches a secret-dependent line; with IBPB first, the
observations agree (by `ni_exit_verw` and `ibpb_guards`). -/
theorem v2_leak :
    (run anyMd [.ind 7 9] (trained mA)).cache ≠ (run anyMd [.ind 7 9] (trained mB)).cache ∧
      obs (run anyMd ([.ibpb, .ind 7 9] ++ [.verw]) (trained mA)) =
        obs (run anyMd ([.ibpb, .ind 7 9] ++ [.verw]) (trained mB)) := by
  refine ⟨fun h => ?_, ni_exit_verw anyMd rfl lowPub _ _ _ ⟨lo_AB.1, rfl, rfl⟩
    (ibpb_guards _ _ _ _ _)⟩
  have := congrFun h (P + 1)
  simp [run, kstep, anyMd, mA, mB, trained, touch, upd, P] at this

/-! ## Lower bounds over every program -/

/-- Buffer growth of a `VERW`-free program does not depend on the state. -/
def grow : List KI → Nat
  | [] => 0
  | .ld _ :: is => grow is + 1
  | .chk i n _ _ :: is => grow is + (if i < n then 1 else 0)
  | _ :: is => grow is

theorem buf_shape (W : World) (q : List KI) (hq : KI.verw ∉ q) (m : M) :
    ∃ pre, (run W q m).buf = pre ++ m.buf ∧ pre.length = grow q := by
  induction q generalizing m with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons k is ih =>
    simp only [List.mem_cons, not_or] at hq
    obtain ⟨pre, h1, h2⟩ := ih hq.2 (kstep W k m)
    cases k with
    | ld a => exact ⟨pre ++ [m.mem a], by simp only [run]; rw [h1]; simp [kstep], by simp [h2, grow]⟩
    | chk i n b f =>
      by_cases hi : i < n
      · exact ⟨pre ++ [m.mem (b + i)], by simp only [run]; rw [h1]; simp [kstep, hi], by simp [h2, grow, hi]⟩
      · refine ⟨pre, ?_, by simp [h2, grow, hi]⟩
        simp only [run]; rw [h1]; simp only [kstep, hi, if_false]; split <;> rfl
    | ind s t =>
      refine ⟨pre, ?_, by simp [h2, grow]⟩
      simp only [run]; rw [h1]; simp only [kstep]; cases m.bp s <;> simp only <;> (try split) <;> rfl
    | verw => exact absurd rfl hq.1
    | ibpb => exact ⟨pre, h1, by simp [h2, grow]⟩

/-- **`VERW` is necessary.** In every world, a `VERW`-free program cannot make
two different buffers look the same. -/
theorem verw_necessary (W : World) (q : List KI) (hq : KI.verw ∉ q) (m1 m2 : M)
    (hd : m1.buf ≠ m2.buf) :
    (run W q m1).buf ≠ (run W q m2).buf := by
  obtain ⟨p1, e1, l1⟩ := buf_shape W q hq m1
  obtain ⟨p2, e2, l2⟩ := buf_shape W q hq m2
  intro h
  rw [e1, e2] at h
  have := congrArg (List.drop (grow q)) h
  rw [← l1, List.drop_left, l1, ← l2, List.drop_left] at this
  exact hd this

/-- **Exit cost lower bound.** After a kernel body that leaves the secret in
the buffers (`[.ld 5]` on `mA`/`mB`), every exit sequence that makes the
buffers agree contains at least one `VERW`. -/
theorem exit_cost_lb (W : World) (q : List KI)
    (h : (run W ([.ld 5] ++ q) mA).buf = (run W ([.ld 5] ++ q) mB).buf) : 1 ≤ (bcost q).1 := by
  have hv : KI.verw ∈ q := by
    if hq : KI.verw ∈ q then exact hq else
    rw [run_append, run_append] at h
    exact absurd h (verw_necessary W q hq _ _ (by simp [run, kstep, mA, mB]))
  clear h
  simp only [bcost]
  induction q with
  | nil => cases hv
  | cons k is ih =>
    simp only [cnt]
    rcases List.mem_cons.1 hv with e | e
    · subst e; simp [verwC]
    · have := ih e; omega

/-- **IBPB is necessary.** A prefix with no IBPB and no indirect branch at site
`s` keeps the predictor entry the user trained at `s`, in every world. -/
theorem ibpb_necessary (W : World) (q : List KI) (s : Nat) (hq : KI.ibpb ∉ q)
    (hs : ∀ t, KI.ind s t ∉ q) (m : M) : (run W q m).bp s = m.bp s := by
  induction q generalizing m with
  | nil => rfl
  | cons k is ih =>
    simp only [List.mem_cons, not_or] at hq
    have hs' : ∀ t, KI.ind s t ∉ is := fun t h => hs t (List.mem_cons_of_mem _ h)
    simp only [run]; rw [ih hq.2 hs']
    cases k with
    | ld => rfl
    | chk i n b f => simp only [kstep]; split; rfl; split <;> rfl
    | ind s' t =>
      have : s' ≠ s := fun e => hs t (by simp [e])
      simp [kstep, upd, Ne.symm this]
    | verw => simp only [kstep]; split <;> rfl
    | ibpb => exact absurd rfl hq.1

/-- The placement `IBPB; body; VERW` has barrier cost exactly one `VERW` and
one IBPB on top of the body's fences, matching both lower bounds. -/
theorem placement_cost (body : List KI) :
    bcost ([.ibpb] ++ body ++ [.verw]) =
      ((bcost body).1 + 1, (bcost body).2.1 + 1, (bcost body).2.2) := by
  simp [bcost, cnt_append, cnt, verwC, ibpbC, fenceC]; omega

end FormLang.Experiments.X86Spec
