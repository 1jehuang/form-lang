import FormLang.Tenancy
import FormLang.Lemmas

/-!
# Toy two-tenant machine: impossibility, and the isolation price proven minimal

A machine shared by tenants `a` and `b`: per-tenant memory words, one shared
architectural register `reg` (results are read from it), and a shared cache/TLB tag
`tag` recording whose translation is cached. A load misses unless the tag is the
loader's. Instructions: `ld u`, `st u`, `li v`, `fl` (flush the tag).

* `bare_leaks`, `toy_impossible`: on the bare machine (any tenant may run any
  instruction) results leak through `reg`; hence **no design is both cost-complete
  relative to the bare machine and noninterfering**, under either timing policy,
  and in fact no noninterfering design provides the bare machine at any price.
* `secureK_ni`: the toy kernel (`get` = flush then load, `put` = li then store) is
  noninterfering with timing included; `dataK_ni`: the timing-excluded kernel
  (`get` = plain load) is noninterfering on results.
* `dataK_exact`: the timing-excluded kernel's `get` costs exactly what the bare `ld`
  costs (isolation price zero on results).
* `secureK_price`: the timing-included kernel's `get` costs exactly one miss, one
  flush and one instruction more than a warm bare load.
* `isolation_price_minimal`: **every** timing-noninterfering design whose `get`
  meets the load spec pays at least one miss on a warm repeated `get`, where the bare
  machine pays zero: the miss in the price is unavoidable among secure designs.
-/

namespace FormLang.Tenancy.Toy

inductive Tn2 | a | b deriving DecidableEq
inductive Res2 | insn | miss | flush deriving DecidableEq

structure TSt where
  mem : Tn2 → Nat
  reg : Nat
  tag : Option Tn2

inductive TI | ld (u : Tn2) | st (u : Tn2) | li (v : Nat) | fl

def c3 (i m f : Nat) : Cost Res2 := ⟨fun | .insn => i | .miss => m | .flush => f⟩

def tstep : TI → TSt → TSt × Cost Res2
  | .ld u, s => ({ s with reg := s.mem u, tag := some u }, c3 1 (if s.tag = some u then 0 else 1) 0)
  | .st u, s => ({ s with mem := fun v => if v = u then s.reg else s.mem v }, c3 1 0 0)
  | .li v, s => ({ s with reg := v }, c3 1 0 0)
  | .fl, s => ({ s with tag := none }, c3 1 0 1)

abbrev TM : Iface Res2 := ⟨TI, TSt, tstep⟩

def s0 : TSt := ⟨fun _ => 0, 0, none⟩
def out (s : TSt) : Nat := s.reg

/-! ## Impossibility -/

/-- The bare machine as a design: any tenant runs any instruction. -/
abbrev bare : Grounded TM Tn2 := ⟨Tn2 × TI, Prod.fst, fun o => .op o.2⟩

/-- `b` loads 7 into the shared register; `a` then reads it (through `st`). -/
theorem bare_leaks : ¬ NI .excluded (bare.toDesign out) s0 := by
  intro h
  have := mask_excl_eq.mp (h .a [(.b, .li 7), (.a, .st .a)])
  simp [Design.run, Design.purge, view, bare, post, exec, tstep, out, s0] at this

/-- **No design is both noninterfering and cost-complete relative to the bare
machine** (two tenants), whether timing is included or excluded; indeed no
noninterfering design provides the bare machine at any price. -/
theorem toy_impossible (tp : Timing) :
    ¬ ∃ (D : Design Res2 Tn2) (d0 : D.St) (π : Cost Res2),
      NI tp D d0 ∧ Provides D (bare.toDesign out) d0 s0 π :=
  no_secure_provides bare_leaks tp

theorem toy_not_complete (tp : Timing) :
    ¬ ∃ (D : Design Res2 Tn2) (d0 : D.St), NI tp D d0 ∧ CostComplete D (bare.toDesign out) d0 s0 :=
  fun ⟨D, d0, h1, h2⟩ => toy_impossible tp ⟨D, d0, 0, h1, h2⟩

/-! ## The toy kernels -/

inductive KT | get (u : Tn2) | put (u : Tn2) (v : Nat)

def KT.owner : KT → Tn2 | .get u => u | .put u _ => u

/-- `ff = true`: flush before every load (timing included). -/
def kcode (ff : Bool) : KT → Prog TI TSt
  | .get u => if ff then .seq (.op .fl) (.op (.ld u)) else .op (.ld u)
  | .put u v => .seq (.op (.li v)) (.op (.st u))

abbrev kern (ff : Bool) : Grounded TM Tn2 := ⟨KT, KT.owner, kcode ff⟩

theorem get_exec (ff : Bool) (u : Tn2) (s : TSt) :
    exec tstep (kcode ff (.get u)) s = ({ s with reg := s.mem u, tag := some u },
      if ff then c3 2 1 1 else c3 1 (if s.tag = some u then 0 else 1) 0) := by
  cases ff
  · rfl
  · simp only [kcode, exec, seqC, tstep, if_true]
    refine Prod.ext rfl (Cost.ext (funext fun r => ?_))
    cases r <;> simp [c3]

theorem put_exec (ff : Bool) (u : Tn2) (v : Nat) (s : TSt) :
    exec tstep (kcode ff (.put u v)) s =
      ({ s with reg := v, mem := fun w => if w = u then v else s.mem w }, c3 2 0 0) := by
  simp only [kcode, exec, seqC, tstep]
  refine Prod.ext rfl (Cost.ext (funext fun r => ?_))
  cases r <;> simp [c3]

theorem kview (ff : Bool) (tp : Timing) (hf : tp = .included → ff = true) (u : Tn2) :
    ∀ (t : List KT) (s s' : TSt), s.mem u = s'.mem u →
    (view u (((kern ff).toDesign out).run t s)).map (mask tp) =
      (view u (((kern ff).toDesign out).run (((kern ff).toDesign out).purge u t) s')).map (mask tp)
  | [], _, _, _ => rfl
  | o :: t, s, s', hs => by
    by_cases h : o.owner = u
    · have hp : ((kern ff).toDesign out).purge u (o :: t) = o :: ((kern ff).toDesign out).purge u t := by
        simp [Design.purge, kern, h]
      rw [hp]
      simp only [Design.run, view_cons, Grounded.toDesign, kern, h, if_true, List.map_cons, post, cost]
      cases o with
      | get w =>
        simp only [KT.owner] at h; subst h
        rw [get_exec, get_exec]
        congr 1
        · cases tp
          · simp only [hf rfl, if_true, mask, out, hs]
          · simp [mask, out, hs]
        · exact kview ff tp hf w t _ _ hs
      | put w v =>
        simp only [KT.owner] at h; subst h
        rw [put_exec, put_exec]
        congr 1
        exact kview ff tp hf w t _ _ (by simp)
    · have hp : ((kern ff).toDesign out).purge u (o :: t) = ((kern ff).toDesign out).purge u t := by
        simp [Design.purge, kern, h]
      rw [hp]
      simp only [Design.run, view_cons, Grounded.toDesign, kern, h, if_false]
      apply kview ff tp hf u t _ _
      cases o with
      | get w => simp only [post, get_exec]; exact hs
      | put w v =>
        simp only [post, put_exec]
        simp only [KT.owner] at h
        simp [Ne.symm h, hs]

/-- **The timing-included toy kernel is noninterfering, timing included.** -/
theorem secureK_ni (tp : Timing) : NI tp ((kern true).toDesign out) s0 :=
  fun u t => kview true tp (fun _ => rfl) u t s0 s0 rfl

/-- **The timing-excluded toy kernel is noninterfering on results.** -/
theorem dataK_ni : NI .excluded ((kern false).toDesign out) s0 :=
  fun u t => kview false .excluded (fun h => nomatch h) u t s0 s0 rfl

/-- Timing excluded: `get` costs exactly the bare load, from every state. -/
theorem dataK_exact (u : Tn2) (s : TSt) :
    cost TM (kcode false (.get u)) s = cost TM (.op (.ld u)) s := rfl

/-- Timing included: `get` costs a constant, exactly one miss, one flush and one
instruction more than a warm bare load. -/
theorem secureK_price (u : Tn2) (s : TSt) (hw : s.tag = some u) :
    cost TM (kcode true (.get u)) s = c3 2 1 1 ∧ cost TM (.op (.ld u)) s = c3 1 0 0 := by
  refine ⟨by simp [cost, get_exec], ?_⟩
  simp [cost, exec, tstep, hw]

/-! ## Minimality of the price among secure designs -/

/-- The load spec: the result is the tenant's word and its translation is cached. -/
def GetSpec (u : Tn2) : TSt → TSt → Prop := fun s s' => s'.reg = s.mem u ∧ s'.tag = some u

/-- Starting from a foreign or empty tag, any program meeting the load spec misses. -/
theorem needs_miss (u : Tn2) (Q : Prog TI TSt) (hQ : Meets TM (GetSpec u) Q) (s : TSt)
    (hs : s.tag ≠ some u) : 1 ≤ (cost TM Q s).get .miss := by
  apply Nat.pos_of_ne_zero; intro h0
  have hp := zero_preserves tstep .miss (fun a b => a.tag ≠ some u → b.tag ≠ some u)
    (fun _ h => h) (fun _ _ _ h1 h2 h => h2 (h1 h)) (fun o s h => by
      cases o with
      | ld v =>
        simp only [tstep, c3] at h ⊢
        split at h
        · rename_i hv; intro hu; rw [← hv]; exact hu
        · cases h
      | st _ | li _ => exact id
      | fl => intro _ h'; cases h') Q s h0
  exact hp hs (hQ s).2

/-- Bare: a repeated warm load misses zero times. -/
theorem bare_warm_free (u : Tn2) (s : TSt) :
    (cost TM (.op (.ld u)) (post TM (.op (.ld u)) s)).get .miss = 0 := by
  simp [cost, post, exec, tstep, c3]

/-- **The isolation price is minimal among secure designs.** Any design on this
machine that is noninterfering with timing included, and whose `get` operations
meet the load spec, pays at least one miss on a repeated `get` by the same tenant
with no one else running, where the bare machine pays none. The timing-included
kernel pays exactly one (`secureK_price`). -/
theorem isolation_price_minimal (G : Grounded TM Tn2) (ga gb : G.Op)
    (ha : G.owner ga = .a) (hb : G.owner gb = .b)
    (hga : Meets TM (GetSpec .a) (G.code ga)) (hgb : Meets TM (GetSpec .b) (G.code gb))
    (hni : NI .included (G.toDesign out) s0) :
    1 ≤ (cost TM (G.code ga) (post TM (G.code ga) s0)).get .miss := by
  have h := hni .a [ga, gb, ga]
  rw [map_mask_incl, map_mask_incl] at h
  simp [Design.run, Design.purge, view, ha, hb] at h
  have e := h.2
  rw [← e]
  apply needs_miss .a _ hga
  rw [(hgb _).2]; intro h'; cases h'

end FormLang.Tenancy.Toy
