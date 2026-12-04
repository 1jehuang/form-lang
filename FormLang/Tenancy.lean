import FormLang.Optimal
import FormLang.Ledger

/-!
# Multi-tenant noninterference, cost-completeness relative to secure designs,
# and a two-tier (Linux + side-door) kernel

Security is defined *independently* of any kernel, as multi-tenant
noninterference over traces (Goguen-Meseguer purge style):

* a `Design` is any multi-tenant system: operations owned by tenants, a state,
  and a step returning the next state, a result for the owner, and an exact cost;
* tenant `u` observes its own results, and (when `Timing.included`) its own
  costs; `NI tp D s0`: what `u` observes on any trace equals what it observes when
  every other tenant's operations are purged.

`Timing` is the parameter: `included` makes timing (exact cost vectors) part of
what must not leak; `excluded` drops it (a ledger entry, `timingLedger`).

`Provides D E π`: every operation of `E` is offered by `D` to the same tenant
with the same results on every trace, at cost at most `E`'s cost plus `π`.
`π = 0` is cost-completeness of `D` relative to `E`.

Main results here (generic):
* `ni_transfer`, `no_secure_provides`: if `E` leaks results, no noninterfering
  design provides `E` at any price (the toy instance is in `TenancyToy.lean`).
* `local_view_eq`, `local_ni`: partitioned designs are noninterfering, with timing.
* The two-tier kernel `Kernel`: Linux tier and side-door tier; `kernel_ni`;
  `linux_zero_cost`; `union_complete`; `universal_included`/`universal_excluded`:
  every operation of every secure design built on the same machine is provided
  at exactly its cost plus the isolation price `π`.
* Invariants: `cap_tenant_scoped`, `share_public_only`,
  `cross_tenant_flush_unskippable`, `fork_reseeds`, `restore_owner_only`.
* `unaware_linux_only`, `quota_bounds_aware`.
-/

namespace FormLang.Tenancy

inductive Timing | included | excluded deriving DecidableEq

variable {R Tn : Type} [DecidableEq Tn]

structure Design (R Tn : Type) where
  Op : Type
  St : Type
  owner : Op → Tn
  step : Op → St → St × Nat × Cost R

/-- Pointwise relation between two lists. -/
inductive LRel {α β : Type} (P : α → β → Prop) : List α → List β → Prop
  | nil : LRel P [] []
  | cons {a b l l'} : P a b → LRel P l l' → LRel P (a :: l) (b :: l')

theorem LRel.fst_eq {α : Type} {P : (Nat × α) → (Nat × α) → Prop}
    (hP : ∀ a b, P a b → a.1 = b.1) : ∀ {l l'}, LRel P l l' → l.map Prod.fst = l'.map Prod.fst
  | _, _, .nil => rfl
  | _, _, .cons h r => by simp only [List.map_cons, hP _ _ h, LRel.fst_eq hP r]

namespace Design
variable (D : Design R Tn)

/-- The event log of a trace: owner, result, cost of each operation. -/
def run : List D.Op → D.St → List (Tn × Nat × Cost R)
  | [], _ => []
  | o :: t, s => (D.owner o, (D.step o s).2) :: run t (D.step o s).1

def final : List D.Op → D.St → D.St
  | [], s => s
  | o :: t, s => final t (D.step o s).1

def purge (u : Tn) (t : List D.Op) : List D.Op := t.filter (fun o => decide (D.owner o = u))
end Design

/-- What tenant `u` sees of a log: its own results and costs, in order. -/
def view (u : Tn) (l : List (Tn × Nat × Cost R)) : List (Nat × Cost R) :=
  (l.filter (fun e => decide (e.1 = u))).map (·.2)

theorem view_cons (u v : Tn) (x : Nat × Cost R) (l : List (Tn × Nat × Cost R)) :
    view u ((v, x) :: l) = if v = u then x :: view u l else view u l := by
  by_cases h : v = u <;> simp [view, List.filter_cons, h]

/-- What the timing policy lets a tenant observe of one event. -/
def mask : Timing → Nat × Cost R → Nat × Cost R
  | .included, x => x
  | .excluded, x => (x.1, 0)

/-- **Multi-tenant noninterference**, independent of any kernel. -/
def NI (tp : Timing) (D : Design R Tn) (s0 : D.St) : Prop :=
  ∀ u t, (view u (D.run t s0)).map (mask tp) = (view u (D.run (D.purge u t) s0)).map (mask tp)

theorem mask_excl_eq {l l' : List (Nat × Cost R)} :
    l.map (mask .excluded) = l'.map (mask .excluded) ↔ l.map Prod.fst = l'.map Prod.fst := by
  induction l generalizing l' with
  | nil => cases l' <;> simp
  | cons x l ih =>
    cases l' with
    | nil => simp
    | cons y l' => simp [mask, ih]

theorem map_mask_incl (l : List (Nat × Cost R)) : l.map (mask .included) = l := by
  induction l <;> simp [mask, *]

theorem NI.weaken {tp : Timing} {D : Design R Tn} {s0 : D.St} (h : NI tp D s0) : NI .excluded D s0 := by
  intro u t
  cases tp
  · have := congrArg (List.map (mask .excluded)) (h u t)
    have hid : ∀ l : List (Nat × Cost R), l.map (mask .included) = l := by
      intro l; induction l <;> simp [mask, *]
    rwa [hid, hid] at this
  · exact h u t

/-- `D` provides every operation of `E` to the same tenant, same results on every
trace, at no more than `E`'s cost plus `π`. -/
def Provides (D E : Design R Tn) (d0 : D.St) (e0 : E.St) (π : Cost R) : Prop :=
  ∃ tr : E.Op → D.Op, (∀ e, D.owner (tr e) = E.owner e) ∧
    ∀ u t, LRel (fun a b => a.1 = b.1 ∧ a.2 ≤ b.2 + π) (view u (D.run (t.map tr) d0)) (view u (E.run t e0))

/-- Cost-complete relative to `E`: provides at price zero. -/
def CostComplete (D E : Design R Tn) (d0 : D.St) (e0 : E.St) : Prop := Provides D E d0 e0 0

theorem purge_map {D E : Design R Tn} (tr : E.Op → D.Op) (htr : ∀ e, D.owner (tr e) = E.owner e)
    (u : Tn) (t : List E.Op) : D.purge u (t.map tr) = (E.purge u t).map tr := by
  induction t with
  | nil => rfl
  | cons e t ih =>
    by_cases h : E.owner e = u <;>
      simp_all [Design.purge, List.filter_cons]

/-- **Noninterference transfers backwards along `Provides`.** -/
theorem ni_transfer {D E : Design R Tn} {d0 : D.St} {e0 : E.St} {π : Cost R}
    (hD : NI .excluded D d0) (hP : Provides D E d0 e0 π) : NI .excluded E e0 := by
  obtain ⟨tr, htr, h⟩ := hP
  intro u t
  have key : ∀ t, (view u (D.run (t.map tr) d0)).map Prod.fst = (view u (E.run t e0)).map Prod.fst :=
    fun t => LRel.fst_eq (fun _ _ h => h.1) (h u t)
  rw [mask_excl_eq, ← key, ← key, ← purge_map tr htr]
  exact mask_excl_eq.mp (hD u _)

/-- **Impossibility schema.** If `E` leaks results across tenants, then no
noninterfering design (under either timing policy) provides `E`, at any price;
in particular none is cost-complete relative to `E`. -/
theorem no_secure_provides {E : Design R Tn} {e0 : E.St} (hE : ¬ NI .excluded E e0) (tp : Timing) :
    ¬ ∃ (D : Design R Tn) (d0 : D.St) (π : Cost R), NI tp D d0 ∧ Provides D E d0 e0 π :=
  fun ⟨_, _, _, hni, hp⟩ => hE (ni_transfer hni.weaken hp)

/-! ## Partitioned designs: each operation reads and writes only its owner's part -/

structure Local (R Tn : Type) where
  Op : Type
  P : Type
  owner : Op → Tn
  step : Op → P → P × Nat × Cost R

def pupd {P : Type} (k : Tn → P) (u : Tn) (x : P) : Tn → P := fun v => if v = u then x else k v

namespace Local
variable (L : Local R Tn)

/-- The design: state is one part per tenant; an operation touches only its owner's part. -/
abbrev toDesign : Design R Tn where
  Op := L.Op
  St := Tn → L.P
  owner := L.owner
  step o k := (pupd k (L.owner o) (L.step o (k (L.owner o))).1, (L.step o (k (L.owner o))).2)

/-- A tenant's solo run on its own part. -/
def lrun (u : Tn) : List L.Op → L.P → List (Nat × Cost R)
  | [], _ => []
  | o :: t, p => if L.owner o = u then (L.step o p).2 :: lrun u t (L.step o p).1 else lrun u t p

def lfinal (u : Tn) : List L.Op → L.P → L.P
  | [], p => p
  | o :: t, p => if L.owner o = u then lfinal u t (L.step o p).1 else lfinal u t p

/-- What `u` sees depends only on its own part and its own operations. -/
theorem local_view_eq (u : Tn) : ∀ (t : List L.Op) (k : Tn → L.P),
    view u (L.toDesign.run t k) = L.lrun u t (k u)
  | [], _ => rfl
  | o :: t, k => by
    change view u ((L.owner o, (L.step o (k (L.owner o))).2) ::
        L.toDesign.run t (pupd k (L.owner o) (L.step o (k (L.owner o))).1)) = _
    rw [view_cons, local_view_eq u t]
    by_cases h : L.owner o = u
    · subst h; simp [lrun, pupd]
    · simp [lrun, pupd, h, Ne.symm h]

theorem local_final_eq (u : Tn) : ∀ (t : List L.Op) (k : Tn → L.P),
    L.toDesign.final t k u = L.lfinal u t (k u)
  | [], _ => rfl
  | o :: t, k => by
    change L.toDesign.final t (pupd k (L.owner o) (L.step o (k (L.owner o))).1) u = _
    rw [local_final_eq u t]
    by_cases h : L.owner o = u
    · subst h; simp [lfinal, pupd]
    · simp [lfinal, pupd, h, Ne.symm h]

theorem lrun_purge (u : Tn) : ∀ (t : List L.Op) (p : L.P),
    L.lrun u (L.toDesign.purge u t) p = L.lrun u t p
  | [], _ => rfl
  | o :: t, p => by
    change L.lrun u ((o :: t).filter (fun o => decide (L.owner o = u))) p = _
    rw [List.filter_cons]
    by_cases h : L.owner o = u
    · simp only [h, decide_true, if_true, lrun]; exact congrArg _ (lrun_purge u t _)
    · simp only [h, decide_false, if_false, lrun]; exact lrun_purge u t _

theorem lfinal_purge (u : Tn) : ∀ (t : List L.Op) (p : L.P),
    L.lfinal u (L.toDesign.purge u t) p = L.lfinal u t p
  | [], _ => rfl
  | o :: t, p => by
    change L.lfinal u ((o :: t).filter (fun o => decide (L.owner o = u))) p = _
    rw [List.filter_cons]
    by_cases h : L.owner o = u
    · simp only [h, decide_true, if_true, lfinal]; exact lfinal_purge u t _
    · simp only [h, decide_false, if_false, lfinal]; exact lfinal_purge u t _

/-- **Partitioned designs are noninterfering, timing included.** -/
theorem local_ni (tp : Timing) (k0 : Tn → L.P) : NI tp L.toDesign k0 := by
  intro u t
  exact congrArg (List.map (mask tp)) ((L.local_view_eq u t k0).trans
    ((L.lrun_purge u t (k0 u)).symm.trans (L.local_view_eq u (L.toDesign.purge u t) k0).symm))

/-- The owner's part is the only one an operation changes. -/
theorem other_parts (o : L.Op) (k : Tn → L.P) (v : Tn) (hv : v ≠ L.owner o) :
    (L.toDesign.step o k).1 v = k v := by
  show pupd k (L.owner o) _ v = k v
  simp [pupd, hv]

/-! ### Quotas: bounded contention on shared resources -/

/-- The same partitioned design, plus a contention surcharge that may depend on the
whole state (other tenants' activity) but never on results, bounded by quota `q`. -/
abbrev withQuota (sur : L.Op → (Tn → L.P) → Cost R) : Design R Tn where
  Op := L.Op
  St := Tn → L.P
  owner := L.owner
  step o k := (pupd k (L.owner o) (L.step o (k (L.owner o))).1,
    (L.step o (k (L.owner o))).2.1, (L.step o (k (L.owner o))).2.2 + sur o k)

/-- **Quotas bound the effect of others.** Under any mix of other tenants'
operations, `u` gets exactly its solo results, and each of its operations costs at
most its solo cost plus the quota. -/
theorem quota_bounds_aware (sur : L.Op → (Tn → L.P) → Cost R) (q : Cost R)
    (hq : ∀ o k, sur o k ≤ q) (u : Tn) : ∀ (t : List L.Op) (k : Tn → L.P),
    LRel (fun a b => a.1 = b.1 ∧ a.2 ≤ b.2 + q) (view u ((L.withQuota sur).run t k)) (L.lrun u t (k u))
  | [], _ => .nil
  | o :: t, k => by
    change LRel _ (view u ((L.owner o, (L.step o (k (L.owner o))).2.1,
      (L.step o (k (L.owner o))).2.2 + sur o k) ::
        (L.withQuota sur).run t (pupd k (L.owner o) (L.step o (k (L.owner o))).1))) _
    rw [view_cons]
    simp only [lrun]
    by_cases h : L.owner o = u
    · subst h; simp only [if_true]
      refine .cons ⟨rfl, Cost.add_le_add (Cost.le_refl _) (hq o k)⟩ ?_
      have := quota_bounds_aware sur q hq (L.owner o) t
        (pupd k (L.owner o) (L.step o (k (L.owner o))).1)
      simpa [pupd] using this
    · simp only [h, if_false]
      have := quota_bounds_aware sur q hq u t (pupd k (L.owner o) (L.step o (k (L.owner o))).1)
      simpa [pupd, Ne.symm h] using this

end Local

/-! ## Designs built on a machine -/

/-- A design built on machine `M`: each operation runs machine code; the result is
read from the machine state (the architectural return register). -/
structure Grounded (M : Iface R) (Tn : Type) where
  Op : Type
  owner : Op → Tn
  code : Op → Prog M.Op M.St

abbrev Grounded.toDesign {M : Iface R} (out : M.St → Nat) (G : Grounded M Tn) : Design R Tn where
  Op := G.Op
  St := M.St
  owner := G.owner
  step o s := (post M (G.code o) s, out (post M (G.code o) s), cost M (G.code o) s)

/-! ## The two-tier kernel -/

structure Part (S : Type) where
  vm : S
  seed : Nat
  snaps : Nat → Option (S × Nat)

def supd {α : Type} (f : Nat → α) (k : Nat) (x : α) : Nat → α := fun j => if j = k then x else f j

/-- Kernel parameters over machine `M`: Linux-tier syscalls with their HAL code,
public content, the zero-copy public map, side-door constant costs, and the
isolation price `π` (world switch, including flushes protecting other tenants). -/
structure KParams (R : Type) (M : Iface R) where
  out : M.St → Nat
  LOp : Type
  lcode : LOp → Prog M.Op M.St
  pub : Nat → Nat
  install : Nat → M.St → M.St
  cShare : Cost R
  cSnap : Cost R
  π : Cost R

variable {M : Iface R}

inductive KOp (Tn LOp MOp MSt : Type)
  | lin (u : Tn) (l : LOp)
  | side (u : Tn) (q : Prog MOp MSt)
  | share (u : Tn) (f : Nat)
  | snap (u : Tn) (k : Nat)
  | fork (u : Tn) (k : Nat)
  | restore (u : Tn) (k : Nat)

namespace KParams
variable (K : KParams R M)

abbrev Op (Tn : Type) := KOp Tn K.LOp M.Op M.St

def owner : K.Op Tn → Tn
  | .lin u _ | .side u _ | .share u _ | .snap u _ | .fork u _ | .restore u _ => u

/-- The operation's work, without the world switch. -/
def body : K.Op Tn → Part M.St → Part M.St × Nat × Cost R
  | .lin _ l, p => ({ p with vm := post M (K.lcode l) p.vm }, K.out (post M (K.lcode l) p.vm),
      cost M (K.lcode l) p.vm)
  | .side _ q, p => ({ p with vm := post M q p.vm }, K.out (post M q p.vm), cost M q p.vm)
  | .share _ f, p => ({ p with vm := K.install (K.pub f) p.vm },
      K.out (K.install (K.pub f) p.vm), K.cShare)
  | .snap _ k, p => ({ p with snaps := supd p.snaps k (some (p.vm, p.seed)) }, 0, K.cSnap)
  | .fork _ k, p => ({ p with snaps := supd p.snaps k (some (p.vm, p.seed)), seed := p.seed + 1 },
      0, K.cSnap)
  | .restore _ k, p => match p.snaps k with
    | some (v, _) => ({ p with vm := v, seed := p.seed + 1 }, 1, K.cSnap)
    | none => (p, 0, 0)

/-- Each operation: world switch (price `π`), then the body. -/
def kstep (o : K.Op Tn) (p : Part M.St) : Part M.St × Nat × Cost R :=
  ((K.body o p).1, (K.body o p).2.1, K.π + (K.body o p).2.2)

abbrev loc (Tn : Type) : Local R Tn := ⟨K.Op Tn, Part M.St, K.owner, K.kstep⟩

/-- The kernel as a multi-tenant design. -/
abbrev Kernel (Tn : Type) [DecidableEq Tn] : Design R Tn := (K.loc Tn).toDesign

def init (_ : KParams R M) {Tn : Type} (s0 : M.St) : Tn → Part M.St := fun _ => ⟨s0, 0, fun _ => none⟩

/-- **The kernel is noninterfering**, timing included. -/
theorem kernel_ni (tp : Timing) (k0 : Tn → Part M.St) : NI tp (K.Kernel Tn) k0 :=
  (K.loc Tn).local_ni tp k0

/-- **Linux tier is zero-cost**: a syscall costs exactly the HAL price of its code
(the sum of the machine's per-instruction prices along its run) plus the isolation
price, and does exactly what its code does. -/
theorem linux_zero_cost (u : Tn) (l : K.LOp) (p : Part M.St) :
    K.kstep (.lin u l) p = ({ p with vm := post M (K.lcode l) p.vm },
      K.out (post M (K.lcode l) p.vm), K.π + cost M (K.lcode l) p.vm) := rfl

/-- The Linux tier is a sub-tier of the side door: same effect, same cost. -/
theorem linux_in_side (u : Tn) (l : K.LOp) (p : Part M.St) :
    K.kstep (.lin u l) p = K.kstep (.side u (K.lcode l)) p := rfl

/-- **The union is cost-complete up to `π`**: any machine program, run by a tenant
on its own partition, is a single kernel operation costing exactly its machine cost plus `π`. -/
theorem union_complete (u : Tn) (q : Prog M.Op M.St) (p : Part M.St) :
    (K.kstep (.side u q) p).2.2 = K.π + cost M q p.vm ∧
    (K.kstep (.side u q) p).1.vm = post M q p.vm := ⟨rfl, rfl⟩

/-! ### Universality among secure designs -/

/-- Map an operation of a design on `M` to the side door. -/
def tr (G : Grounded M Tn) (o : G.Op) : K.Op Tn := .side (G.owner o) (G.code o)

theorem solo (G : Grounded M Tn) (hout : True) (u : Tn) : ∀ (t : List G.Op) (p : Part M.St),
    (K.loc Tn).lrun u (t.map (K.tr G)) p =
      (view u ((G.toDesign K.out).run ((G.toDesign K.out).purge u t) p.vm)).map
        (fun x => (x.1, K.π + x.2))
  | [], _ => rfl
  | o :: t, p => by
    by_cases h : G.owner o = u
    · rw [show (K.loc Tn).lrun u ((o :: t).map (K.tr G)) p = (K.kstep (K.tr G o) p).2 ::
          (K.loc Tn).lrun u (t.map (K.tr G)) (K.kstep (K.tr G o) p).1 by
            simp [Local.lrun, loc, owner, tr, h]]
      simp only [Design.purge, List.filter_cons, h, decide_true, if_true]
      have := solo G hout u t (K.kstep (K.tr G o) p).1
      simp only [Design.purge] at this
      rw [this]
      simp only [Design.run, view_cons, List.map_cons]
      simp only [Grounded.toDesign, h, if_true, List.map_cons]
      rfl
    · rw [show (K.loc Tn).lrun u ((o :: t).map (K.tr G)) p =
          (K.loc Tn).lrun u (t.map (K.tr G)) p by simp [Local.lrun, loc, owner, tr, h]]
      simp only [Design.purge, List.filter_cons, h, decide_false]
      have := solo G hout u t p
      simp only [Design.purge] at this
      exact this

/-- **Universality, timing excluded.** For every design built on the same machine
(secure or not), its operations are offered by the kernel to the same tenant; the
tenant gets exactly the results and costs it would get running alone, plus `π`.
If the design is noninterfering (results), those are exactly its results on the
actual trace. -/
theorem universal_excluded (G : Grounded M Tn) (s0 : M.St) (hG : NI .excluded (G.toDesign K.out) s0)
    (u : Tn) (t : List G.Op) :
    (view u ((K.Kernel Tn).run (t.map (K.tr G)) (K.init s0))).map Prod.fst =
      (view u ((G.toDesign K.out).run t s0)).map Prod.fst ∧
    view u ((K.Kernel Tn).run (t.map (K.tr G)) (K.init s0)) =
      (view u ((G.toDesign K.out).run ((G.toDesign K.out).purge u t) s0)).map
        (fun x => (x.1, K.π + x.2)) := by
  have hv : view u ((K.Kernel Tn).run (t.map (K.tr G)) (K.init s0)) = _ :=
    ((K.loc Tn).local_view_eq u _ _).trans (K.solo G trivial u t _)
  refine ⟨?_, hv⟩
  have := mask_excl_eq.mp (hG u t)
  rw [hv, List.map_map, this]; rfl

/-- **Universality, timing included.** If the design is noninterfering with timing
included, the kernel provides it at price exactly `π`: same results, and each
operation costs exactly the design's cost on the actual trace plus `π`. -/
theorem universal_included (G : Grounded M Tn) (s0 : M.St) (hG : NI .included (G.toDesign K.out) s0)
    (u : Tn) (t : List G.Op) :
    view u ((K.Kernel Tn).run (t.map (K.tr G)) (K.init s0)) =
      (view u ((G.toDesign K.out).run t s0)).map (fun x => (x.1, K.π + x.2)) := by
  rw [(K.universal_excluded G s0 hG.weaken u t).2]
  have := hG u t
  rw [map_mask_incl, map_mask_incl] at this
  rw [this]

theorem lrel_of_eq {l : List (Nat × Cost R)} (π : Cost R) :
    LRel (fun a b => a.1 = b.1 ∧ a.2 ≤ b.2 + π) (l.map (fun x => (x.1, π + x.2))) l := by
  induction l with
  | nil => exact .nil
  | cons x l ih =>
    refine .cons ⟨rfl, fun r => ?_⟩ ih
    simp only [Cost.add_get]; omega

/-- **Secure cost-completeness.** The kernel is noninterfering, and provides every
timing-noninterfering design on the same machine at price `π`. -/
theorem secure_cost_complete (tp : Timing) (G : Grounded M Tn) (s0 : M.St)
    (hG : NI .included (G.toDesign K.out) s0) :
    NI tp (K.Kernel Tn) (K.init s0) ∧ Provides (K.Kernel Tn) (G.toDesign K.out) (K.init s0) s0 K.π :=
  ⟨K.kernel_ni tp _, K.tr G, fun _ => rfl, fun u t => by
    have e := K.universal_included G s0 hG u t
    exact e ▸ lrel_of_eq _⟩

/-! ### Side-door safety invariants -/

/-- **Capabilities are scoped to the owner's resources**: an operation never
changes another tenant's partition, snapshots, or seed. -/
theorem cap_tenant_scoped (o : K.Op Tn) (k : Tn → Part M.St) (v : Tn) (hv : v ≠ K.owner o) :
    ((K.Kernel Tn).step o k).1 v = k v :=
  (K.loc Tn).other_parts o k v hv

/-- **Cross-tenant sharing is only of public content**: `share` reads nothing but the
public store and the caller's own partition, and costs a constant (zero-copy). -/
theorem share_public_only (u : Tn) (f : Nat) (k : Tn → Part M.St) :
    ((K.Kernel Tn).step (.share u f) k).1 u = { k u with vm := K.install (K.pub f) (k u).vm } ∧
    ((K.Kernel Tn).step (.share u f) k).2.2 = K.π + K.cShare := by
  simp [Kernel, Local.toDesign, loc, owner, kstep, body, pupd]

/-- **The kernel-enforced world switch cannot be skipped**: every operation of every
tenant, including every side-door operation, pays at least `π`. -/
theorem cross_tenant_flush_unskippable (o : K.Op Tn) (p : Part M.St) : K.π ≤ (K.kstep o p).2.2 :=
  fun r => by simp only [kstep, Cost.add_get]; omega

/-- Seeds stored in snapshots are never newer than the live seed. -/
def Fresh (p : Part M.St) : Prop := ∀ j v sd, p.snaps j = some (v, sd) → sd ≤ p.seed

theorem fresh_init (s0 : M.St) : Fresh (⟨s0, 0, fun _ => none⟩ : Part M.St) :=
  fun _ _ _ h => nomatch h

theorem fresh_step (o : K.Op Tn) (p : Part M.St) (h : Fresh p) : Fresh (K.kstep o p).1 := by
  intro j v sd hj
  cases o with
  | lin | side | share => exact h j v sd hj
  | snap _ k | fork _ k =>
    simp only [kstep, body, supd] at hj ⊢
    split at hj
    · cases hj; omega
    · have := h j v sd hj; omega
  | restore _ k =>
    cases hs : p.snaps k with
    | none => simp only [kstep, body, hs] at hj ⊢; exact h j v sd hj
    | some x =>
      obtain ⟨w, sw⟩ := x
      simp only [kstep, body, hs] at hj ⊢
      have := h j v sd hj; omega

/-- **Fork and restore reseed the CSPRNG**: afterwards the live seed is strictly
newer than every seed ever captured in a snapshot, so no two executions resumed from
one snapshot share a random stream with it. -/
theorem fork_reseeds (u : Tn) (j : Nat) (p : Part M.St) (h : Fresh p) :
    (∀ jj v sd, (K.kstep (.fork u j) p).1.snaps jj = some (v, sd) → sd < (K.kstep (.fork u j) p).1.seed) ∧
    (∀ v sd, p.snaps j = some (v, sd) →
      (K.kstep (.restore u j) p).1.vm = v ∧ sd < (K.kstep (.restore u j) p).1.seed) := by
  refine ⟨fun jj v sd hj => ?_, fun v sd hj => ?_⟩
  · simp only [kstep, body, supd] at hj ⊢
    split at hj
    · cases hj; omega
    · have := h jj v sd hj; omega
  · have := h j v sd hj
    simp only [kstep, body, hj, true_and]; omega

/-- **Restore only by the owner**: a tenant's partition after any trace, with any
mix of other tenants, is determined by its own operations alone; so every
snapshot it holds, and every state it restores, was created by itself. -/
theorem restore_owner_only (u : Tn) (t : List (K.Op Tn)) (k : Tn → Part M.St) :
    (K.Kernel Tn).final t k u = (K.Kernel Tn).final ((K.Kernel Tn).purge u t) k u := by
  exact ((K.loc Tn).local_final_eq u t k).trans (((K.loc Tn).lfinal_purge u t (k u)).symm.trans
    ((K.loc Tn).local_final_eq u ((K.loc Tn).toDesign.purge u t) k).symm)

/-! ### Linux-observational equivalence -/

/-- Linux reference semantics: only syscalls, run with their HAL code. -/
def linuxRef (Tn : Type) : Grounded M Tn := ⟨Tn × K.LOp, Prod.fst, fun o => K.lcode o.2⟩

/-- The Linux syscalls of tenant `u` in a kernel trace. -/
def linOps (u : Tn) : List (K.Op Tn) → List (Tn × K.LOp)
  | [] => []
  | .lin v l :: t => if v = u then (v, l) :: linOps u t else linOps u t
  | _ :: t => linOps u t

/-- `u` is unaware: all of its operations are Linux syscalls. -/
def Unaware (u : Tn) (t : List (K.Op Tn)) : Prop :=
  ∀ o ∈ t, K.owner o = u → ∃ l, o = .lin u l

theorem lin_solo (u : Tn) : ∀ (t : List (K.Op Tn)) (p : Part M.St), K.Unaware u t →
    (K.loc Tn).lrun u t p =
      (view u (((K.linuxRef Tn).toDesign K.out).run (K.linOps u t) p.vm)).map
        (fun x => (x.1, K.π + x.2))
  | [], _, _ => rfl
  | o :: t, p, hu => by
    have hu' : K.Unaware u t := fun o' h' => hu o' (List.mem_cons_of_mem _ h')
    have ho := hu o List.mem_cons_self
    by_cases h : K.owner o = u
    · obtain ⟨l, rfl⟩ := ho h
      simp only [Local.lrun, loc, owner, if_true, linOps]
      rw [lin_solo u t _ hu']
      simp only [Design.run, view_cons, Grounded.toDesign, linuxRef, if_true, List.map_cons]
      rfl
    · have hl : K.linOps u (o :: t) = K.linOps u t := by
        cases o <;> simp only [linOps] <;> (try split) <;> simp_all [owner]
      simp only [Local.lrun, loc, h, if_false, hl]
      exact lin_solo u t p hu'

/-- **Linux-observational equivalence.** Whatever other (aware) tenants do (side
doors, deferred flushes inside their partitions, forks, snapshots, CoW maps of
public files), an unaware tenant observes exactly a trace that Linux semantics
allows: the run of its own syscalls under the Linux reference semantics, with the
same results, each cost exactly the Linux cost plus `π`. -/
theorem unaware_linux_only (u : Tn) (t : List (K.Op Tn)) (hu : K.Unaware u t) (s0 : M.St) :
    view u ((K.Kernel Tn).run t (K.init s0)) =
      (view u (((K.linuxRef Tn).toDesign K.out).run (K.linOps u t) s0)).map
        (fun x => (x.1, K.π + x.2)) := by
  exact ((K.loc Tn).local_view_eq u t _).trans (K.lin_solo u t _ hu)

end KParams

/-- Ledger entry used when timing is excluded from noninterference. -/
def timingLedger : Assumption :=
  ⟨"timing channels out of scope: costs compared with solo costs, not hidden", True⟩

end FormLang.Tenancy
