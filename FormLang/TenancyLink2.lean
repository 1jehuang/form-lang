import FormLang.TenancyLink

/-!
# Linking the whole two-tier kernel to shared hardware

`TenancyLink` links only the Linux ld/st tier. Here every kernel operation is
implemented on the shared set-indexed cache + PCID TLB hardware (`SetHw`):

* Linux tier and **side door**: arbitrary programs (sequencing, branching on the
  tenant's own state, bounded loops) of loads/stores, run after the world-switch flush;
* **snapshots**: `snap`/`fork` save the tenant's memory region and register in a
  per-tenant hardware table, `restore` writes back only the tenant's addresses;
* `share` (the zero-copy public map is the identity in this model).

The private machine `VM` is a warm private partition (own memory, register, private
cache/TLB view) with a `cold` operation; the kernel's Linux code and the lifted side
door programs start with `cold`, matching the hardware flush.
`hw_refines_kernel2`: every tenant's observations of the hardware equal its view of
`kp.Kernel`, for well-formed traces (accesses to own addresses; branch conditions read
only own state; no `cold` in tenant programs). `full_end_to_end` then transfers
noninterference and cost-completeness at price `π`.

Page coloring (no switch code, price 0) is linked in `TenancyLink2Color`.
-/

namespace FormLang.Tenancy.Link2
open Link (Res toCost toCost_add)

structure VSt where
  mem : Nat → Nat
  reg : Nat
  cache : Nat → Option Nat
  tlb : Nat → Option Nat

inductive VOp | acc (o : SetHw.Op) | cold

def mpost : SetHw.Op → (Nat → Nat) → (Nat → Nat)
  | .ld _, m => m
  | .st a v, m => SetHw.upd m a v

variable (n : Nat)

def vacc (o : SetHw.Op) (s : VSt) : VSt × Cost Res :=
  (⟨mpost o s.mem, s.mem o.addr, SetHw.upd s.cache (o.addr % n) (some o.addr),
      SetHw.upd s.tlb (o.addr % n) (some o.addr)⟩,
    toCost ⟨1, if s.cache (o.addr % n) = some o.addr then 0 else 1,
      if s.tlb (o.addr % n) = some o.addr then 0 else 1, 0⟩)

def VM : Iface Res where
  Op := VOp
  St := VSt
  step o s := match o with
    | .acc o => vacc n o s
    | .cold => ({ s with cache := fun _ => none, tlb := fun _ => none }, 0)

def cSnap : Cost Res := toCost ⟨1, 0, 0, 0⟩

def kp : KParams Res (VM n) where
  out s := s.reg
  LOp := SetHw.Op
  lcode o := .seq (.op .cold) (.op (.acc o))
  pub _ := 0
  install _ s := s
  cShare := 0
  cSnap := cSnap
  π := toCost SetHw.π

variable {Tn : Type} [DecidableEq Tn] (own : Nat → Tn)

structure HS (Tn : Type) where
  hw : SetHw.S Tn
  reg : Tn → Nat
  seed : Tn → Nat
  snaps : Tn → Nat → Option ((Nat → Nat) × Nat)

def tupd {α : Type} (f : Tn → α) (u : Tn) (x : α) : Tn → α := fun v => if v = u then x else f v

def tview (u : Tn) : Option (Tn × Nat) → Option Nat
  | some (v, a) => if v = u then some a else none
  | none => none

def alpha (u : Tn) (h : HS Tn) : VSt := ⟨h.hw.mem, h.reg u, h.hw.cache, fun i => tview u (h.hw.tlb i)⟩

/-- The hardware executing tenant `u`'s code (accesses to others' addresses are rejected). -/
def HI (u : Tn) : Iface Res where
  Op := VOp
  St := HS Tn
  step o h := match o with
    | .acc o => if own o.addr = u then
        ({ h with hw := (SetHw.ex1 n u o.raw h.hw).1, reg := tupd h.reg u (h.hw.mem o.addr) },
          toCost (SetHw.ex1 n u o.raw h.hw).2)
      else (h, toCost ⟨1, 0, 0, 0⟩)
    | .cold => (h, 0)

def trP (u : Tn) : Prog VOp VSt → Prog VOp (HS Tn)
  | .op o => .op o
  | .skip => .skip
  | .seq p q => .seq (trP u p) (trP u q)
  | .ite c p q => .ite (fun h => c (alpha u h)) (trP u p) (trP u q)
  | .rep k p => .rep k (trP u p)

/-- World switch: the flush of `SetHw.kpre`. -/
def sw (u : Tn) (h : HS Tn) : HS Tn := { h with hw := (SetHw.exL n u SetHw.kpre h.hw).1 }

def hbody (u : Tn) (q : Prog VOp VSt) (h : HS Tn) : HS Tn × Nat × Cost Res :=
  ((exec (HI n own u).step (trP u q) h).1, (exec (HI n own u).step (trP u q) h).1.reg u,
    toCost SetHw.π + (exec (HI n own u).step (trP u q) h).2)

/-- The hardware kernel. -/
def hstep : (kp n).Op Tn → HS Tn → HS Tn × Nat × Cost Res
  | .lin u l, h => hbody n own u (.op (.acc l)) (sw n u h)
  | .side u q, h => hbody n own u q (sw n u h)
  | .share u _, h => (sw n u h, h.reg u, toCost SetHw.π + 0)
  | .snap u k, h => ({ sw n u h with
      snaps := tupd h.snaps u (supd (h.snaps u) k (some (h.hw.mem, h.reg u))) }, 0,
      toCost SetHw.π + cSnap)
  | .fork u k, h => ({ sw n u h with
      snaps := tupd h.snaps u (supd (h.snaps u) k (some (h.hw.mem, h.reg u))),
      seed := tupd h.seed u (h.seed u + 1) }, 0, toCost SetHw.π + cSnap)
  | .restore u k, h => match h.snaps u k with
    | some (m, r) => ({ sw n u h with
        hw := { (sw n u h).hw with mem := fun a => if own a = u then m a else h.hw.mem a },
        reg := tupd h.reg u r, seed := tupd h.seed u (h.seed u + 1) }, 1, toCost SetHw.π + cSnap)
    | none => (sw n u h, 0, toCost SetHw.π + 0)

def hobs (u : Tn) : List ((kp n).Op Tn) → HS Tn → List (Nat × Cost Res)
  | [], _ => []
  | o :: t, h => (if (kp n).owner o = u then [(hstep n own o h).2] else []) ++
      hobs u t (hstep n own o h).1

/-- Lifting hardware requests to kernel operations: side-door programs start cold. -/
def liftOp : (kp n).Op Tn → (kp n).Op Tn
  | .side u q => .side u (.seq (.op .cold) q)
  | o => o

/-! ## Well-formedness -/

def OwnC (u : Tn) (c : VSt → Bool) : Prop :=
  ∀ s s' : VSt, (∀ a, own a = u → s.mem a = s'.mem a) → s.reg = s'.reg → s.cache = s'.cache →
    s.tlb = s'.tlb → c s = c s'

def Wq (u : Tn) : Prog VOp VSt → Prop
  | .op (.acc o) => own o.addr = u
  | .op .cold => False
  | .skip => True
  | .seq p q => Wq u p ∧ Wq u q
  | .ite c p q => OwnC own u c ∧ Wq u p ∧ Wq u q
  | .rep _ p => Wq u p

def OkOp : (kp n).Op Tn → Prop
  | .lin u l => own l.addr = u
  | .side u q => Wq own u q
  | _ => True

def WF (t : List ((kp n).Op Tn)) : Prop := ∀ o ∈ t, OkOp n own o

/-! ## Generic simulation through sequencing and loops -/

section Gen
variable {A B : Type}

theorem sim_seqC (Rl : A → B → Prop) (f g : A → A × Cost Res) (f' g' : B → B × Cost Res)
    (hf : ∀ a b, Rl a b → Rl (f a).1 (f' b).1 ∧ (f a).2 = (f' b).2)
    (hg : ∀ a b, Rl a b → Rl (g a).1 (g' b).1 ∧ (g a).2 = (g' b).2) :
    ∀ a b, Rl a b → Rl (seqC f g a).1 (seqC f' g' b).1 ∧ (seqC f g a).2 = (seqC f' g' b).2 := by
  intro a b h
  obtain ⟨h1, e1⟩ := hf a b h
  obtain ⟨h2, e2⟩ := hg _ _ h1
  exact ⟨h2, by simp only [seqC, e1, e2]⟩

theorem sim_iterC (Rl : A → B → Prop) (f : A → A × Cost Res) (f' : B → B × Cost Res)
    (hf : ∀ a b, Rl a b → Rl (f a).1 (f' b).1 ∧ (f a).2 = (f' b).2) :
    ∀ k a b, Rl a b → Rl (iterC f k a).1 (iterC f' k b).1 ∧ (iterC f k a).2 = (iterC f' k b).2
  | 0, _, _, h => ⟨h, rfl⟩
  | k + 1, a, b, h => sim_seqC Rl f _ f' _ hf (sim_iterC Rl f f' hf k) a b h

theorem pres_seqC (P : A → A → Prop) (htr : ∀ a b c, P a b → P b c → P a c)
    (f g : A → A × Cost Res) (hf : ∀ a, P a (f a).1) (hg : ∀ a, P a (g a).1) :
    ∀ a, P a (seqC f g a).1 := fun a => htr _ _ _ (hf a) (hg _)

theorem pres_iterC (P : A → A → Prop) (hrf : ∀ a, P a a) (htr : ∀ a b c, P a b → P b c → P a c)
    (f : A → A × Cost Res) (hf : ∀ a, P a (f a).1) : ∀ k a, P a (iterC f k a).1
  | 0, a => hrf a
  | k + 1, a => pres_seqC P htr f _ hf (pres_iterC P hrf htr f hf k) a

end Gen

/-! ## Program simulation -/

/-- During tenant `u`'s code: hardware and private partition agree on own memory, the
register, the cache and `u`'s view of the TLB. -/
def Full (u : Tn) (h : HS Tn) (v : VSt) : Prop :=
  (∀ a, own a = u → h.hw.mem a = v.mem a) ∧ h.reg u = v.reg ∧ h.hw.cache = v.cache ∧
    (fun i => tview u (h.hw.tlb i)) = v.tlb

theorem tview_eq (u : Tn) (x : Option (Tn × Nat)) (a : Nat) :
    (tview u x = some a) = (x = some (u, a)) := by
  apply propext; cases x with
  | none => simp [tview]
  | some p =>
    obtain ⟨v, b⟩ := p
    by_cases h : v = u
    · subst h; simp [tview]
    · simp only [tview, h, ↓reduceIte]; simp only [reduceCtorEq, false_iff]
      intro e; cases e; exact h rfl

theorem sim_acc (u : Tn) (o : SetHw.Op) (ho : own o.addr = u) (h : HS Tn) (v : VSt)
    (hr : Full own u h v) :
    Full own u ((HI n own u).step (.acc o) h).1 ((VM n).step (.acc o) v).1 ∧
      ((HI n own u).step (.acc o) h).2 = ((VM n).step (.acc o) v).2 := by
  obtain ⟨hm, hg, hc, ht⟩ := hr
  have hma := hm _ ho
  have htl : (h.hw.tlb (o.addr % n) = some (u, o.addr)) = (v.tlb (o.addr % n) = some o.addr) := by
    rw [← ht]; exact (tview_eq u _ _).symm
  cases o with
  | ld b =>
    simp only [SetHw.Op.addr] at ho hma htl
    refine ⟨⟨fun a ha => ?_, ?_, ?_, ?_⟩, ?_⟩
    · simpa [HI, VM, vacc, ho, SetHw.Op.raw, SetHw.ex1, mpost, SetHw.Op.addr] using hm a ha
    · simp [HI, VM, vacc, ho, tupd, hma, SetHw.Op.addr]
    · simp [HI, VM, vacc, ho, SetHw.Op.raw, SetHw.ex1, hc, SetHw.Op.addr]
    · funext i
      simp only [HI, VM, vacc, ho, ↓reduceIte, SetHw.Op.raw, SetHw.ex1, SetHw.upd, SetHw.Op.addr]
      split
      · simp [tview]
      · rw [← ht]
    · simp only [HI, VM, vacc, ho, ↓reduceIte, SetHw.Op.raw, SetHw.ex1, SetHw.acc, hc, htl,
        SetHw.Op.addr]
      congr 2
  | st b x =>
    simp only [SetHw.Op.addr] at ho hma htl
    refine ⟨⟨fun a ha => ?_, ?_, ?_, ?_⟩, ?_⟩
    · simp only [HI, VM, vacc, SetHw.Op.addr, ho, ↓reduceIte, SetHw.Op.raw, SetHw.ex1, mpost,
        SetHw.upd]
      split
      · rfl
      · exact hm a ha
    · simp [HI, VM, vacc, ho, tupd, hma, SetHw.Op.addr]
    · simp [HI, VM, vacc, ho, SetHw.Op.raw, SetHw.ex1, hc, SetHw.Op.addr]
    · funext i
      simp only [HI, VM, vacc, ho, ↓reduceIte, SetHw.Op.raw, SetHw.ex1, SetHw.upd, SetHw.Op.addr]
      split
      · simp [tview]
      · rw [← ht]
    · simp only [HI, VM, vacc, ho, ↓reduceIte, SetHw.Op.raw, SetHw.ex1, SetHw.acc, hc, htl,
        SetHw.Op.addr]
      congr 2

theorem sim_prog (u : Tn) : ∀ (q : Prog VOp VSt), Wq own u q → ∀ (h : HS Tn) (v : VSt),
    Full own u h v →
    Full own u (exec (HI n own u).step (trP u q) h).1 (exec (VM n).step q v).1 ∧
      (exec (HI n own u).step (trP u q) h).2 = (exec (VM n).step q v).2
  | .op (.acc o), hw, h, v, hr => sim_acc n own u o hw h v hr
  | .op .cold, hw, _, _, _ => hw.elim
  | .skip, _, _, _, hr => ⟨hr, rfl⟩
  | .seq p q, hw, h, v, hr =>
    sim_seqC (Full own u) _ _ _ _ (sim_prog u p hw.1) (sim_prog u q hw.2) h v hr
  | .ite c p q, hw, h, v, hr => by
    have hcv : c (alpha u h) = c v := by
      obtain ⟨hm, hg, hc, ht⟩ := hr
      exact hw.1 _ _ hm hg hc ht
    simp only [trP, exec, hcv]
    split
    · exact sim_prog u p hw.2.1 h v hr
    · exact sim_prog u q hw.2.2 h v hr
  | .rep k p, hw, h, v, hr => sim_iterC (Full own u) _ _ (sim_prog u p hw) k h v hr

/-- Tenant `u`'s code changes only `u`'s memory and register, never snapshots or seeds. -/
def Pres (u : Tn) (h h' : HS Tn) : Prop :=
  (∀ a, own a ≠ u → h'.hw.mem a = h.hw.mem a) ∧ (∀ w, w ≠ u → h'.reg w = h.reg w) ∧
    h'.snaps = h.snaps

theorem frame (u : Tn) : ∀ (q : Prog VOp (HS Tn)) (h : HS Tn),
    Pres own u h (exec (HI n own u).step q h).1
  | .op (.acc o), h => by
    by_cases ho : own o.addr = u
    · refine ⟨fun a ha => ?_, fun w hw => ?_, ?_⟩
      · have : a ≠ o.addr := fun e => ha (e ▸ ho)
        simp only [exec, HI, ho, ↓reduceIte]; exact SetHw.raw_mem n u o _ a this
      · simp [exec, HI, ho, tupd, hw]
      · simp [exec, HI, ho]
    · simp only [exec, HI, ho, ↓reduceIte]; exact ⟨fun _ _ => rfl, fun _ _ => rfl, rfl⟩
  | .op .cold, _ => ⟨fun _ _ => rfl, fun _ _ => rfl, rfl⟩
  | .skip, _ => ⟨fun _ _ => rfl, fun _ _ => rfl, rfl⟩
  | .seq p q, h => pres_seqC (Pres own u) ptr _ _ (frame u p) (frame u q) h
  | .ite c p q, h => by
    simp only [exec]; split
    · exact frame u p h
    · exact frame u q h
  | .rep k p, h => pres_iterC (Pres own u) (fun _ => ⟨fun _ _ => rfl, fun _ _ => rfl, rfl⟩) ptr _
      (frame u p) k h
where ptr : ∀ a b c : HS Tn, Pres own u a b → Pres own u b c → Pres own u a c :=
  fun _ _ _ h1 h2 => ⟨fun x hx => (h2.1 x hx).trans (h1.1 x hx),
    fun w hw => (h2.2.1 w hw).trans (h1.2.1 w hw), h2.2.2.trans h1.2.2⟩

/-! ## The kernel step on hardware -/

/-- Snapshot tables agree on own memory and the register. -/
def SR (u : Tn) : Option ((Nat → Nat) × Nat) → Option (VSt × Nat) → Prop
  | none, none => True
  | some (m, r), some (v, _) => (∀ a, own a = u → m a = v.mem a) ∧ r = v.reg
  | _, _ => False

/-- Between operations: own memory, register and snapshot table agree. -/
def Bd (u : Tn) (h : HS Tn) (p : Part VSt) : Prop :=
  (∀ a, own a = u → h.hw.mem a = p.vm.mem a) ∧ h.reg u = p.vm.reg ∧
    ∀ k, SR own u (h.snaps u k) (p.snaps k)

theorem zadd (c : Cost Res) : 0 + c = c := Cost.ext (funext fun _ => Nat.zero_add _)

theorem side_step (u : Tn) (q : Prog VOp VSt) (hq : Wq own u q) (h : HS Tn) (p : Part VSt)
    (hb : Bd own u h p) :
    (hbody n own u q (sw n u h)).2 = ((kp n).kstep (.side u (.seq (.op .cold) q)) p).2 ∧
      Bd own u (hbody n own u q (sw n u h)).1 ((kp n).kstep (.side u (.seq (.op .cold) q)) p).1 := by
  have hf : Full own u (sw n u h) ((VM n).step .cold p.vm).1 :=
    ⟨hb.1, hb.2.1, rfl, funext fun _ => rfl⟩
  obtain ⟨⟨hm, hg, -, -⟩, hc⟩ := sim_prog n own u q hq _ _ hf
  have hP := frame n own u (trP u q) (sw n u h)
  refine ⟨?_, hm, hg, fun k => ?_⟩
  · simp only [hbody, KParams.kstep, KParams.body, post, cost, exec, seqC, hg, hc]
    simp only [kp, VM]; rw [zadd]
  · simp only [hbody, KParams.kstep, KParams.body]
    rw [hP.2.2]; exact hb.2.2 k

theorem owner_lift (o : (kp n).Op Tn) : (kp n).owner (liftOp n o) = (kp n).owner o := by
  cases o <;> rfl

theorem step_own (o : (kp n).Op Tn) (u : Tn) (hu : (kp n).owner o = u) (ho : OkOp n own o)
    (h : HS Tn) (p : Part VSt) (hb : Bd own u h p) :
    (hstep n own o h).2 = ((kp n).kstep (liftOp n o) p).2 ∧
      Bd own u (hstep n own o h).1 ((kp n).kstep (liftOp n o) p).1 := by
  cases o with
  | lin v l => have hu : v = u := hu; subst hu; exact side_step n own v (.op (.acc l)) ho h p hb
  | side v q => have hu : v = u := hu; subst hu; exact side_step n own v q ho h p hb
  | share v f =>
    have hu : v = u := hu; subst hu
    exact ⟨by simp [hstep, liftOp, KParams.kstep, KParams.body, kp, hb.2.1], hb⟩
  | snap v k =>
    have hu : v = u := hu; subst hu
    refine ⟨rfl, hb.1, hb.2.1, fun j => ?_⟩
    simp only [hstep, liftOp, KParams.kstep, KParams.body, tupd, ↓reduceIte, supd]
    by_cases hj : j = k
    · simp only [hj, ↓reduceIte]; exact ⟨hb.1, hb.2.1⟩
    · simp only [hj, ↓reduceIte]; exact hb.2.2 j
  | fork v k =>
    have hu : v = u := hu; subst hu
    refine ⟨rfl, hb.1, hb.2.1, fun j => ?_⟩
    simp only [hstep, liftOp, KParams.kstep, KParams.body, tupd, ↓reduceIte, supd]
    by_cases hj : j = k
    · simp only [hj, ↓reduceIte]; exact ⟨hb.1, hb.2.1⟩
    · simp only [hj, ↓reduceIte]; exact hb.2.2 j
  | restore v k =>
    have hu : v = u := hu; subst hu
    have hs := hb.2.2 k
    simp only [hstep, liftOp, KParams.kstep, KParams.body]
    cases hh : h.snaps v k with
    | none =>
      cases e : p.snaps k with
      | none => exact ⟨rfl, hb⟩
      | some _ => rw [hh, e] at hs; exact False.elim hs
    | some x =>
      cases e : p.snaps k with
      | none => rw [hh, e] at hs; exact False.elim hs
      | some y =>
        obtain ⟨m, r⟩ := x
        obtain ⟨w, sd⟩ := y
        rw [hh, e] at hs
        obtain ⟨hs1, hs2⟩ := hs
        refine ⟨rfl, fun a ha => ?_, by simp [tupd, hs2], fun j => ?_⟩
        · simp [sw, ha, hs1 a ha]
        · exact hb.2.2 j

theorem sw_pres (u : Tn) (h : HS Tn) :
    (sw n u h).hw.mem = h.hw.mem ∧ (sw n u h).reg = h.reg ∧ (sw n u h).snaps = h.snaps := ⟨rfl, rfl, rfl⟩

theorem step_other (o : (kp n).Op Tn) (u : Tn) (hu : (kp n).owner o ≠ u)
    (h : HS Tn) (p : Part VSt) (hb : Bd own u h p) : Bd own u (hstep n own o h).1 p := by
  cases o with
  | lin v l =>
    have hP := frame n own v (trP v (.op (.acc l))) (sw n v h)
    have hv : v ≠ u := hu
    refine ⟨fun a ha => ?_, ?_, fun k => ?_⟩
    · rw [show (hstep n own (.lin v l) h).1.hw.mem a = _ from hP.1 a (fun e => hv (e ▸ ha))]
      exact hb.1 a ha
    · rw [show (hstep n own (.lin v l) h).1.reg u = _ from hP.2.1 u (Ne.symm hv)]; exact hb.2.1
    · rw [show (hstep n own (.lin v l) h).1.snaps = _ from hP.2.2]; exact hb.2.2 k
  | side v q =>
    have hP := frame n own v (trP v q) (sw n v h)
    have hv : v ≠ u := hu
    refine ⟨fun a ha => ?_, ?_, fun k => ?_⟩
    · rw [show (hstep n own (.side v q) h).1.hw.mem a = _ from hP.1 a (fun e => hv (e ▸ ha))]
      exact hb.1 a ha
    · rw [show (hstep n own (.side v q) h).1.reg u = _ from hP.2.1 u (Ne.symm hv)]; exact hb.2.1
    · rw [show (hstep n own (.side v q) h).1.snaps = _ from hP.2.2]; exact hb.2.2 k
  | share v f => exact hb
  | snap v k =>
    have hv : u ≠ v := Ne.symm hu
    exact ⟨hb.1, hb.2.1, fun j => by simpa [hstep, tupd, hv] using hb.2.2 j⟩
  | fork v k =>
    have hv : u ≠ v := Ne.symm hu
    exact ⟨hb.1, hb.2.1, fun j => by simpa [hstep, tupd, hv] using hb.2.2 j⟩
  | restore v k =>
    have hv : u ≠ v := Ne.symm hu
    simp only [hstep]
    cases h.snaps v k with
    | none => exact hb
    | some x =>
      obtain ⟨m, r⟩ := x
      refine ⟨fun a ha => ?_, by simpa [tupd, hv] using hb.2.1, hb.2.2⟩
      have : own a ≠ v := fun e => hv (ha.symm.trans e)
      simpa [this] using hb.1 a ha

theorem link (u : Tn) : ∀ (t : List ((kp n).Op Tn)) (h : HS Tn) (p : Part VSt),
    WF n own t → Bd own u h p → hobs n own u t h = ((kp n).loc Tn).lrun u (t.map (liftOp n)) p
  | [], _, _, _, _ => rfl
  | o :: t, h, p, hw, hb => by
    have hw' : WF n own t := fun q hq => hw q (List.mem_cons_of_mem _ hq)
    simp only [hobs, List.map_cons, Local.lrun, owner_lift]
    by_cases hu : (kp n).owner o = u
    · obtain ⟨e, hb'⟩ := step_own n own o u hu (hw o List.mem_cons_self) h p hb
      simp only [hu, ↓reduceIte, List.singleton_append, e]
      exact congrArg _ (link u t _ _ hw' hb')
    · simp only [hu, ↓reduceIte, List.nil_append]
      exact link u t _ _ hw' (step_other n own o u hu h p hb)

/-- Initial hardware state: no snapshots, registers 0. -/
def h0 (s : SetHw.S Tn) : HS Tn := ⟨s, fun _ => 0, fun _ => 0, fun _ _ => none⟩
def v0 (s : SetHw.S Tn) : VSt := ⟨s.mem, 0, fun _ => none, fun _ => none⟩

/-- **The shared hardware implements the whole kernel**: Linux tier, side door
programs, snapshots, forks, restores and sharing. -/
theorem hw_refines_kernel2 (u : Tn) (t : List ((kp n).Op Tn)) (hw : WF n own t) (s : SetHw.S Tn) :
    hobs n own u t (h0 s) = view u (((kp n).Kernel Tn).run (t.map (liftOp n)) ((kp n).init (v0 s))) := by
  rw [((kp n).loc Tn).local_view_eq u _ ((kp n).init (v0 s))]
  exact link n own u t (h0 s) _ hw ⟨fun _ _ => rfl, rfl, fun _ => trivial⟩

/-- **Main theorem for the full kernel on shared hardware.** -/
theorem full_end_to_end (G : Grounded (VM n) Tn) (s : SetHw.S Tn)
    (hG : NI .included (G.toDesign (kp n).out) (v0 s)) :
    (∀ u t, WF n own t → hobs n own u t (h0 s) =
      view u (((kp n).Kernel Tn).run (t.map (liftOp n)) ((kp n).init (v0 s)))) ∧
    NI .included ((kp n).Kernel Tn) ((kp n).init (v0 s)) ∧
    Provides ((kp n).Kernel Tn) (G.toDesign (kp n).out) ((kp n).init (v0 s)) (v0 s) (kp n).π :=
  ⟨fun u t hw => hw_refines_kernel2 n own u t hw s, (kp n).secure_cost_complete .included G _ hG⟩

end FormLang.Tenancy.Link2
