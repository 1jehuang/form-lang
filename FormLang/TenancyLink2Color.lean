import FormLang.TenancyLink2

/-!
# Linking the colored kernel (price 0) to shared hardware

Under page coloring (every address's owner is the color of its cache set) the kernel
needs no world-switch code. The hardware keeps caches warm across switches, and each
tenant's private partition is warm too: it sees the cache and TLB entries of its own
colors. `colored_refines_kernel`: every tenant's observations of the shared hardware
equal its view of `kpc.Kernel` (π = 0), for well-formed traces of Linux-tier
operations, side-door programs, sharing, snapshots and forks.

Limit: `restore` is excluded. The kernel's `restore` reinstates the snapshotted
partition including its cache view, which warm hardware cannot reproduce; the flushing
kernel (`TenancyLink2`) covers restore.
-/

namespace FormLang.Tenancy.Link2
open Link (Res toCost toCost_add)

variable (n : Nat) {Tn : Type} [DecidableEq Tn] (own : Nat → Tn) (col : Nat → Tn)

def kpc : KParams Res (VM n) where
  out s := s.reg
  LOp := SetHw.Op
  lcode o := .op (.acc o)
  pub _ := 0
  install _ s := s
  cShare := 0
  cSnap := cSnap
  π := 0

def alphaC (u : Tn) (h : HS Tn) : VSt :=
  ⟨h.hw.mem, h.reg u, fun i => if col i = u then h.hw.cache i else none,
    fun i => if col i = u then tview u (h.hw.tlb i) else none⟩

def trPC (u : Tn) : Prog VOp VSt → Prog VOp (HS Tn)
  | .op o => .op o
  | .skip => .skip
  | .seq p q => .seq (trPC u p) (trPC u q)
  | .ite c p q => .ite (fun h => c (alphaC col u h)) (trPC u p) (trPC u q)
  | .rep k p => .rep k (trPC u p)

def hbodyC (u : Tn) (q : Prog VOp VSt) (h : HS Tn) : HS Tn × Nat × Cost Res :=
  ((exec (HI n own u).step (trPC col u q) h).1, (exec (HI n own u).step (trPC col u q) h).1.reg u,
    0 + (exec (HI n own u).step (trPC col u q) h).2)

/-- The colored hardware kernel: no switch code. -/
def hstepC : (kpc n).Op Tn → HS Tn → HS Tn × Nat × Cost Res
  | .lin u l, h => hbodyC n own col u (.op (.acc l)) h
  | .side u q, h => hbodyC n own col u q h
  | .share u _, h => (h, h.reg u, 0 + 0)
  | .snap u k, h => ({ h with
      snaps := tupd h.snaps u (supd (h.snaps u) k (some (h.hw.mem, h.reg u))) }, 0, 0 + cSnap)
  | .fork u k, h => ({ h with
      snaps := tupd h.snaps u (supd (h.snaps u) k (some (h.hw.mem, h.reg u))),
      seed := tupd h.seed u (h.seed u + 1) }, 0, 0 + cSnap)
  | .restore _ _, h => (h, 0, 0)

def hobsC (u : Tn) : List ((kpc n).Op Tn) → HS Tn → List (Nat × Cost Res)
  | [], _ => []
  | o :: t, h => (if (kpc n).owner o = u then [(hstepC n own col o h).2] else []) ++
      hobsC u t (hstepC n own col o h).1

def OkOpC : (kpc n).Op Tn → Prop
  | .lin u l => own l.addr = u
  | .side u q => Wq own u q
  | .restore _ _ => False
  | _ => True

def WFC (t : List ((kpc n).Op Tn)) : Prop := ∀ o ∈ t, OkOpC n own o

def FullC (u : Tn) (h : HS Tn) (v : VSt) : Prop :=
  (∀ a, own a = u → h.hw.mem a = v.mem a) ∧ h.reg u = v.reg ∧
    (fun i => if col i = u then h.hw.cache i else none) = v.cache ∧
    (fun i => if col i = u then tview u (h.hw.tlb i) else none) = v.tlb

variable {own col}

theorem sim_accC (hcol : ∀ a, own a = col (a % n)) (u : Tn) (o : SetHw.Op) (ho : own o.addr = u)
    (h : HS Tn) (v : VSt) (hr : FullC own col u h v) :
    FullC own col u ((HI n own u).step (.acc o) h).1 ((VM n).step (.acc o) v).1 ∧
      ((HI n own u).step (.acc o) h).2 = ((VM n).step (.acc o) v).2 := by
  obtain ⟨hm, hg, hc, ht⟩ := hr
  have hma := hm _ ho
  have hco : col (o.addr % n) = u := (hcol _).symm.trans ho
  have hc1 : v.cache (o.addr % n) = h.hw.cache (o.addr % n) := by rw [← hc]; simp [hco]
  have htl : (h.hw.tlb (o.addr % n) = some (u, o.addr)) = (v.tlb (o.addr % n) = some o.addr) := by
    rw [← ht]; simp only [hco, ↓reduceIte]; exact (tview_eq u _ _).symm
  cases o with
  | ld b =>
    simp only [SetHw.Op.addr] at ho hma htl hco hc1
    refine ⟨⟨fun a ha => ?_, ?_, ?_, ?_⟩, ?_⟩
    · simpa [HI, VM, vacc, ho, SetHw.Op.raw, SetHw.ex1, mpost, SetHw.Op.addr] using hm a ha
    · simp [HI, VM, vacc, ho, tupd, hma, SetHw.Op.addr]
    · funext i
      simp only [HI, VM, vacc, ho, ↓reduceIte, SetHw.Op.raw, SetHw.ex1, SetHw.upd, SetHw.Op.addr]
      by_cases hi : i = b % n
      · subst hi; simp [hco]
      · simp only [hi, ↓reduceIte]; rw [← hc]
    · funext i
      simp only [HI, VM, vacc, ho, ↓reduceIte, SetHw.Op.raw, SetHw.ex1, SetHw.upd, SetHw.Op.addr]
      by_cases hi : i = b % n
      · subst hi; simp [hco, tview]
      · simp only [hi, ↓reduceIte]; rw [← ht]
    · simp only [HI, VM, vacc, ho, ↓reduceIte, SetHw.Op.raw, SetHw.ex1, SetHw.acc, hc1, htl,
        SetHw.Op.addr]
      congr 2
  | st b x =>
    simp only [SetHw.Op.addr] at ho hma htl hco hc1
    refine ⟨⟨fun a ha => ?_, ?_, ?_, ?_⟩, ?_⟩
    · simp only [HI, VM, vacc, SetHw.Op.addr, ho, ↓reduceIte, SetHw.Op.raw, SetHw.ex1, mpost,
        SetHw.upd]
      split
      · rfl
      · exact hm a ha
    · simp [HI, VM, vacc, ho, tupd, hma, SetHw.Op.addr]
    · funext i
      simp only [HI, VM, vacc, ho, ↓reduceIte, SetHw.Op.raw, SetHw.ex1, SetHw.upd, SetHw.Op.addr]
      by_cases hi : i = b % n
      · subst hi; simp [hco]
      · simp only [hi, ↓reduceIte]; rw [← hc]
    · funext i
      simp only [HI, VM, vacc, ho, ↓reduceIte, SetHw.Op.raw, SetHw.ex1, SetHw.upd, SetHw.Op.addr]
      by_cases hi : i = b % n
      · subst hi; simp [hco, tview]
      · simp only [hi, ↓reduceIte]; rw [← ht]
    · simp only [HI, VM, vacc, ho, ↓reduceIte, SetHw.Op.raw, SetHw.ex1, SetHw.acc, hc1, htl,
        SetHw.Op.addr]
      congr 2

theorem sim_progC (hcol : ∀ a, own a = col (a % n)) (u : Tn) :
    ∀ (q : Prog VOp VSt), Wq own u q → ∀ (h : HS Tn) (v : VSt), FullC own col u h v →
    FullC own col u (exec (HI n own u).step (trPC col u q) h).1 (exec (VM n).step q v).1 ∧
      (exec (HI n own u).step (trPC col u q) h).2 = (exec (VM n).step q v).2
  | .op (.acc o), hw, h, v, hr => sim_accC n hcol u o hw h v hr
  | .op .cold, hw, _, _, _ => hw.elim
  | .skip, _, _, _, hr => ⟨hr, rfl⟩
  | .seq p q, hw, h, v, hr =>
    sim_seqC (FullC own col u) _ _ _ _ (sim_progC hcol u p hw.1) (sim_progC hcol u q hw.2) h v hr
  | .ite c p q, hw, h, v, hr => by
    have hcv : c (alphaC col u h) = c v := by
      obtain ⟨hm, hg, hc, ht⟩ := hr
      exact hw.1 _ _ hm hg hc ht
    simp only [trPC, exec, hcv]
    split
    · exact sim_progC hcol u p hw.2.1 h v hr
    · exact sim_progC hcol u q hw.2.2 h v hr
  | .rep k p, hw, h, v, hr => sim_iterC (FullC own col u) _ _ (sim_progC hcol u p hw) k h v hr

/-- Tenant `v`'s code leaves the sets of other colors untouched. -/
def PresC (v u : Tn) (h h' : HS Tn) : Prop :=
  Pres own v h h' ∧ ∀ i, col i = u → h'.hw.cache i = h.hw.cache i ∧ h'.hw.tlb i = h.hw.tlb i

theorem frameC (hcol : ∀ a, own a = col (a % n)) (v u : Tn) (hvu : v ≠ u) :
    ∀ (q : Prog VOp (HS Tn)) (h : HS Tn), PresC (own := own) (col := col) v u h
      (exec (HI n own v).step q h).1
  | .op (.acc o), h => by
    refine ⟨frame n own v (.op (.acc o)) h, fun i hi => ?_⟩
    by_cases ho : own o.addr = v
    · have : i ≠ o.addr % n := fun e => hvu (ho.symm.trans ((hcol _).trans (e ▸ hi)))
      simp only [exec, HI, ho, ↓reduceIte]
      cases o <;> simp [SetHw.Op.raw, SetHw.ex1, SetHw.upd, SetHw.Op.addr] at this ⊢ <;>
        simp [this]
    · simp only [exec, HI, ho, ↓reduceIte]; simp
  | .op .cold, h => ⟨frame n own v _ h, fun _ _ => ⟨rfl, rfl⟩⟩
  | .skip, h => ⟨frame n own v _ h, fun _ _ => ⟨rfl, rfl⟩⟩
  | .seq p q, h => pres_seqC (PresC v u) ptr _ _ (frameC hcol v u hvu p) (frameC hcol v u hvu q) h
  | .ite c p q, h => by
    simp only [exec]; split
    · exact frameC hcol v u hvu p h
    · exact frameC hcol v u hvu q h
  | .rep k p, h => pres_iterC (PresC v u)
      (fun h => ⟨⟨fun _ _ => rfl, fun _ _ => rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩⟩) ptr _
      (frameC hcol v u hvu p) k h
where ptr : ∀ a b c : HS Tn, PresC (own := own) (col := col) v u a b → PresC v u b c → PresC v u a c :=
  fun _ _ _ h1 h2 => ⟨frame.ptr own v _ _ _ h1.1 h2.1, fun i hi =>
    ⟨(h2.2 i hi).1.trans (h1.2 i hi).1, (h2.2 i hi).2.trans (h1.2 i hi).2⟩⟩

/-- Between operations: own memory, register, own-color cache view and snapshots agree. -/
def BdC (u : Tn) (h : HS Tn) (p : Part VSt) : Prop :=
  FullC own col u h p.vm ∧ ∀ k, SR own u (h.snaps u k) (p.snaps k)

theorem side_stepC (hcol : ∀ a, own a = col (a % n)) (u : Tn) (q : Prog VOp VSt) (hq : Wq own u q)
    (h : HS Tn) (p : Part VSt) (hb : BdC (own := own) (col := col) u h p) :
    (hbodyC n own col u q h).2 = ((kpc n).kstep (.side u q) p).2 ∧
      BdC (own := own) (col := col) u (hbodyC n own col u q h).1 ((kpc n).kstep (.side u q) p).1 := by
  obtain ⟨hF, hc⟩ := sim_progC n hcol u q hq _ _ hb.1
  have hP := frame n own u (trPC col u q) h
  refine ⟨?_, hF, fun k => ?_⟩
  · simp only [hbodyC, KParams.kstep, KParams.body, post, cost, hc, hF.2.1]
    simp only [kpc]
  · simp only [hbodyC, KParams.kstep, KParams.body]
    rw [hP.2.2]; exact hb.2 k

theorem step_ownC (hcol : ∀ a, own a = col (a % n)) (o : (kpc n).Op Tn) (u : Tn)
    (hu : (kpc n).owner o = u) (ho : OkOpC n own o) (h : HS Tn) (p : Part VSt)
    (hb : BdC (own := own) (col := col) u h p) :
    (hstepC n own col o h).2 = ((kpc n).kstep o p).2 ∧
      BdC (own := own) (col := col) u (hstepC n own col o h).1 ((kpc n).kstep o p).1 := by
  cases o with
  | lin v l => have hu : v = u := hu; subst hu; exact side_stepC n hcol v (.op (.acc l)) ho h p hb
  | side v q => have hu : v = u := hu; subst hu; exact side_stepC n hcol v q ho h p hb
  | share v f =>
    have hu : v = u := hu; subst hu
    exact ⟨by simp [hstepC, KParams.kstep, KParams.body, kpc, hb.1.2.1], hb⟩
  | snap v k =>
    have hu : v = u := hu; subst hu
    refine ⟨rfl, hb.1, fun j => ?_⟩
    simp only [hstepC, KParams.kstep, KParams.body, tupd, ↓reduceIte, supd]
    by_cases hj : j = k
    · simp only [hj, ↓reduceIte]; exact ⟨hb.1.1, hb.1.2.1⟩
    · simp only [hj, ↓reduceIte]; exact hb.2 j
  | fork v k =>
    have hu : v = u := hu; subst hu
    refine ⟨rfl, hb.1, fun j => ?_⟩
    simp only [hstepC, KParams.kstep, KParams.body, tupd, ↓reduceIte, supd]
    by_cases hj : j = k
    · simp only [hj, ↓reduceIte]; exact ⟨hb.1.1, hb.1.2.1⟩
    · simp only [hj, ↓reduceIte]; exact hb.2 j
  | restore v k => exact ho.elim

theorem step_otherC (hcol : ∀ a, own a = col (a % n)) (o : (kpc n).Op Tn) (u : Tn)
    (hu : (kpc n).owner o ≠ u) (h : HS Tn) (p : Part VSt) (hb : BdC (own := own) (col := col) u h p) :
    BdC (own := own) (col := col) u (hstepC n own col o h).1 p := by
  have gen : ∀ (v : Tn) (hv : v ≠ u) (h' : HS Tn), PresC (own := own) (col := col) v u h h' →
      BdC (own := own) (col := col) u h' p := by
    intro v hv h' hP
    obtain ⟨⟨hm, hg, hc, ht⟩, hs⟩ := hb
    refine ⟨⟨fun a ha => ?_, ?_, ?_, ?_⟩, fun k => ?_⟩
    · rw [hP.1.1 a (fun e => hv (e ▸ ha))]; exact hm a ha
    · rw [hP.1.2.1 u (Ne.symm hv)]; exact hg
    · rw [← hc]; funext i; by_cases hi : col i = u
      · simp [hi, (hP.2 i hi).1]
      · simp [hi]
    · rw [← ht]; funext i; by_cases hi : col i = u
      · simp [hi, (hP.2 i hi).2]
      · simp [hi]
    · rw [hP.1.2.2]; exact hs k
  cases o with
  | lin v l => exact gen v hu _ (frameC n hcol v u hu _ h)
  | side v q => exact gen v hu _ (frameC n hcol v u hu _ h)
  | share v f => exact hb
  | snap v k =>
    have hv : u ≠ v := Ne.symm hu
    exact ⟨hb.1, fun j => by simpa [hstepC, tupd, hv] using hb.2 j⟩
  | fork v k =>
    have hv : u ≠ v := Ne.symm hu
    exact ⟨hb.1, fun j => by simpa [hstepC, tupd, hv] using hb.2 j⟩
  | restore v k => exact hb

theorem linkC (hcol : ∀ a, own a = col (a % n)) (u : Tn) :
    ∀ (t : List ((kpc n).Op Tn)) (h : HS Tn) (p : Part VSt), WFC n own t →
    BdC (own := own) (col := col) u h p → hobsC n own col u t h = ((kpc n).loc Tn).lrun u t p
  | [], _, _, _, _ => rfl
  | o :: t, h, p, hw, hb => by
    have hw' : WFC n own t := fun q hq => hw q (List.mem_cons_of_mem _ hq)
    simp only [hobsC, Local.lrun]
    by_cases hu : (kpc n).owner o = u
    · obtain ⟨e, hb'⟩ := step_ownC n hcol o u hu (hw o List.mem_cons_self) h p hb
      simp only [hu, ↓reduceIte, List.singleton_append, e]
      exact congrArg _ (linkC hcol u t _ _ hw' hb')
    · simp only [hu, ↓reduceIte, List.nil_append]
      exact linkC hcol u t _ _ hw' (step_otherC n hcol o u hu h p hb)

/-- Cold start: empty caches and TLB. -/
def c0 (m : Nat → Nat) : SetHw.S Tn := ⟨m, fun _ => none, fun _ => none⟩
def vm0 (m : Nat → Nat) : VSt := ⟨m, 0, fun _ => none, fun _ => none⟩

/-- **Colored hardware implements the price-0 kernel.** -/
theorem colored_refines_kernel (hcol : ∀ a, own a = col (a % n)) (u : Tn) (t : List ((kpc n).Op Tn))
    (hw : WFC n own t) (m : Nat → Nat) :
    hobsC n own col u t (h0 (c0 (Tn := Tn) m)) = view u (((kpc n).Kernel Tn).run t ((kpc n).init (vm0 m))) := by
  rw [((kpc n).loc Tn).local_view_eq u _ ((kpc n).init (vm0 m))]
  refine linkC n hcol u t (h0 (c0 (Tn := Tn) m)) _ hw ⟨⟨fun _ _ => rfl, rfl, ?_, ?_⟩, fun _ => trivial⟩
  · funext i; simp [h0, c0, vm0, KParams.init]
  · funext i; simp [h0, c0, vm0, KParams.init, tview]

/-- **Colored end to end**: the colored shared hardware is the price-0 kernel, which is
noninterfering (timing included) and provides every timing-noninterfering design over
the warm partition machine at price 0, i.e. cost-complete. -/
theorem colored_end_to_end (hcol : ∀ a, own a = col (a % n)) (G : Grounded (VM n) Tn)
    (m : Nat → Nat) (hG : NI .included (G.toDesign (kpc n).out) (vm0 m)) :
    (∀ u t, WFC n own t → hobsC n own col u t (h0 (c0 (Tn := Tn) m)) =
      view u (((kpc n).Kernel Tn).run t ((kpc n).init (vm0 m)))) ∧
    NI .included ((kpc n).Kernel Tn) ((kpc n).init (vm0 m)) ∧
    CostComplete ((kpc n).Kernel Tn) (G.toDesign (kpc n).out) ((kpc n).init (vm0 m)) (vm0 m) :=
  ⟨fun u t hw => colored_refines_kernel n hcol u t hw m, (kpc n).secure_cost_complete .included G _ hG⟩

end FormLang.Tenancy.Link2
