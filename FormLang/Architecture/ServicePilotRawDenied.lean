import FormLang.Architecture.ServicePilotDeliveredAD
import FormLang.Architecture.BootCacheData

/-! Denial and normalized delivery relative to the **unprimed** input.

`i = false` is A, `i = true` is B. Memory uses `BootCacheWalk`'s normalized
word view, not byte-addressed ELF tables. `primeAD` commits four supervisor
fills. Only the active tenant's table cells can acquire A/D changes. Delivery
may additionally write `current` and the 176-byte saved frame for `i`.

`denied_data` and `denied_fetch` take the denial itself on `x`. `prefix_data`
and `prefix_fetch` preserve any log of either root's checked user targets.
`data_after` and `fetch_after` also execute a successful prefix after priming,
so the terminal denial is tested on that prefix's final state. They compare
against `x` with only the prefix's actual private stores replayed. `pilot_prefix`
exhibits a nonempty such run for both jobs.

As in `ServicePilotDeliveredAD`, `sup` models the CPL switch, `Trap` is an
external input, and `fetchStep` uses the data TLB and PSC. These results do
not decode a #PF gate or model independent eviction, asynchronous intervention
or timing. -/
namespace FormLang.Architecture.ServicePilotRawDenied
open X86 X86.Ni BootCacheLive BootCacheWalk
open Sys.KBootPages (Tenant Walk privateByte)
open Backend.X64 Backend.X64.Dispatch BootPair BootInterrupt
open ServicePilotDenied (TableByte tbase target access cert_check)
open ServicePilotContextB (sup)
open ServicePilotSupContext (supM ten raw raw_ready raw_cold raw_root raw_peer ld_target)
open ServicePilotStackResidue (Reach reach_not_table walk_reach xlate_reach)
open ServicePilotFetchResidue (primeAD fillAD fillAD_live primeAD_ready
  primeAD_context primeAD_same xfetch fmiss fetchStep fetch_reach)
open ServicePilotDeliveredAD (fetchX access_stable fetch_stable primeAD_root primeAD_peer)
open ServicePilotWitnessElf (pilot)

variable {b : ByteArray} {t : Tenant} {i : Bool} {x s : XSt}

/-! ## The footprint of A/D updates, including the leaf D write -/

/-- Only the first 512 normalized word keys per active table page. -/
def Cell (t : Tenant) (a : Nat) : Prop :=
  ∃ l j, l ≤ 3 ∧ j < 512 ∧ a = tbase t l + j

theorem Cell.table {a : Nat} (h : Cell t a) : TableByte t a := by
  obtain ⟨l, j, hl, hj, rfl⟩ := h
  unfold TableByte tbase
  omega

private structure Effects (t : Tenant) (before after : Nat → Nat) : Prop where
  same : SameMem after before
  off : ∀ a, ¬ Cell t a → after a = before a

private theorem Effects.trans {m n r : Nat → Nat} (h : Effects t m n) (g : Effects t n r) :
    Effects t m r :=
  ⟨g.same.trans h.same, fun a ha => (g.off a ha).trans (h.off a ha)⟩

private theorem Effects.upd {m n : Nat → Nat} (h : Effects t m n) (p v : Nat) :
    Effects t (X86.upd m p v) (X86.upd n p v) := by
  constructor
  · intro a; unfold X86.upd; split
    · exact Same.refl _
    · exact h.same a
  · intro a ha; simp only [X86.upd, h.off a ha]

/-- Track both A writes and the address at which a later D write is possible.
The latter is why a bound on the walk's writes alone would not suffice. -/
private theorem walkL_off (cert : Sys.KBootPages.check b = true) (va a : Nat)
    (off : ¬ Cell t a) : ∀ l w u nx m, l ≤ 3 → Tables b m →
    (walkL va l (tbase t l) w u nx m).2.2 a = m a ∧
    ∀ L, (walkL va l (tbase t l) w u nx m).1 = some L → a ≠ L.addr
  | 0, w, u, nx, m, hl, _ => by
    have ne : a ≠ tbase t 0 + idx va 0 := fun e => off ⟨0, _, hl, idx_lt _ _, e⟩
    rw [walkL]; split
    · refine ⟨by simp only [X86.upd, ne, ite_false], ?_⟩
      intro L hit; cases hit; exact ne
    · exact ⟨rfl, by intro L hit; cases hit⟩
  | l+1, w, u, nx, m, hl, tables => by
    have ne : a ≠ tbase t (l+1) + idx va (l+1) := fun e => off ⟨_, _, hl, idx_lt _ _, e⟩
    rw [walkL]; split
    · next pr =>
      dsimp only; split
      · refine ⟨by simp only [X86.upd, ne, ite_false], ?_⟩
        intro L hit; cases hit; exact ne
      · next np =>
        rw [ServicePilotDenied.link cert tables t l _ (by omega) (idx_lt _ _) pr np]
        refine And.imp (fun e => e.trans (ite_eq_right ne)) id
          (walkL_off cert va a off l _ _ _ _ (by omega)
            (tables_preserved tables (sameMem_upd _ _ _ (same_setA _))))
    · exact ⟨rfl, by intro L hit; cases hit⟩

private theorem walk_off {m : MSt} (live : Live b t m) (psc : PscSound m) (va a : Nat)
    (off : ¬ Cell t a) : (walkFrom m va).2.2 a = m.mem a ∧
    ∀ L, (walkFrom m va).1 = some L → a ≠ L.addr := by
  have cert := cert_check live.certified
  have root : X86.root m = tbase t 3 := by rw [live.activeRoot]; simp [tbase]
  have cached (k p) (hk : k ≤ 2) (hit : m.psc (pcid m) k (pkey va k) = some p) :
      p.1 = tbase t k := by
    have pr := psc va k p hk hit
    rw [root] at pr
    exact ServicePilotDenied.pre_base cert t va k 3 _ _ _ _ p (by decide) live.tables pr
  have base : (start m va).2.1 = tbase t (start m va).1 := by
    unfold X86.start
    split
    · exact cached 0 _ (by decide) (by assumption)
    · split
      · exact cached 1 _ (by decide) (by assumption)
      · split
        · exact cached 2 _ (by decide) (by assumption)
        · exact root
  simp only [walkFrom, base]
  exact walkL_off cert va a off _ _ _ _ _ (start_le m va) live.tables

private theorem miss_off {m : MSt} (live : Live b t m) (psc : PscSound m)
    (va : Nat) (wr : Bool) (a : Nat) (off : ¬ Cell t a) :
    (xmiss m va wr).2.2.2 a = m.mem a := by
  have h := walk_off live psc va a off
  unfold xmiss
  generalize walkFrom m va = r at h ⊢
  rcases r with ⟨_ | L, c, n⟩
  · exact h.1
  · have ne := h.2 L rfl
    dsimp only; split
    · cases wr
      · exact h.1
      · exact (ite_eq_right ne).trans h.1
    · exact h.1

private theorem prime_effects (h : Ready b t x.m) (i : Bool) :
    Effects t x.m.mem (primeAD i x).m.mem := by
  have live : Live b t (supM x.m) := ⟨h.live.certified, h.live.tables, h.live.activeRoot⟩
  have sound : PscSound (supM x.m) := pscSound_same h.psc (SameMem.refl _) rfl rfl
  have l₁ := fillAD_live live (BootWrapped.stack i) true
  have l₂ := fillAD_live l₁ (8*slot false) true
  have l₃ := fillAD_live l₂ (8*slot true) true
  have p₁ := ServicePilotDeliveredAD.fillAD_psc sound (BootWrapped.stack i) true
  have p₂ := ServicePilotDeliveredAD.fillAD_psc p₁ (8*slot false) true
  have p₃ := ServicePilotDeliveredAD.fillAD_psc p₂ (8*slot true) true
  refine ⟨primeAD_same i x, fun a off => ?_⟩
  exact (miss_off l₃ p₃ (8*result) true a off).trans
    ((miss_off l₂ p₂ (8*slot true) true a off).trans
      ((miss_off l₁ p₁ (8*slot false) true a off).trans
        (miss_off live sound (BootWrapped.stack i) true a off)))

private theorem xlate_effects {m : MSt} (h : Ready b t m) (va : Nat) (wr : Bool) :
    Effects t m.mem (xlate m va wr).2.2.2 := by
  refine ⟨xlate_same m va wr, fun a off => ?_⟩
  unfold xlate; split
  · rfl
  · split
    · rfl
    · exact miss_off h.live h.psc va wr a off

private theorem xfetch_effects {m : MSt} (h : Ready b t m) (va : Nat) :
    Effects t m.mem (xfetch m va).2.2.2 := by
  have w : Effects t m.mem (walkFrom m va).2.2 :=
    ⟨walkL_same va _ _ _ _ _ _, fun a ha => (walk_off h.live h.psc va a ha).1⟩
  have refl : Effects t m.mem m.mem := ⟨SameMem.refl _, fun _ _ => rfl⟩
  unfold xfetch; split
  · exact refl
  · split
    · exact refl
    · unfold fmiss
      generalize walkFrom m va = r at w ⊢
      rcases r with ⟨_ | L, c, n⟩
      · exact w
      · dsimp only; split <;> exact w

/-! ## Delivery relative to a reference memory -/

/-- All input obligations precede the supervisor fills. In particular no
`Context`, even for `sup x`, is assumed. -/
structure Input (b : ByteArray) (i : Bool) (x : XSt) : Prop where
  ready : Ready b (ten i) x.m
  cold : ∀ k key, x.m.psc (pcid x.m) k key = none
  root : x.m.mem (token i + 8) = x.m.cr3
  peer : x.m.mem (token i + 16) = token (!i)

/-- Addresses outside the two software write exceptions, including tables. -/
def Outside (i : Bool) (a : Nat) : Prop :=
  a ≠ current ∧ (a < frame i ∨ frame i + 176 ≤ a)

/-- Saved state and complete memory comparison against `m`. `fault` is the
post-attempt state before normalized delivery, not the input to the attempt. -/
structure Outcome (i : Bool) (m : Nat → Nat) (fault : XSt) (tr : Trap) : Prop where
  saved : Saved (install (sup fault) i tr) (save (install (sup fault) i tr)) i
  same : ∀ a, Outside i a → Same ((save (install (sup fault) i tr)).m.mem a) (m a)
  unchanged : ∀ a, Outside i a → ¬ Cell (ten i) a → (save (install (sup fault) i tr)).m.mem a = m a

variable {m n : Nat → Nat} {fault : XSt} {tr : Trap}

theorem Outcome.active (h : Outcome i m fault tr) :
    (save (install (sup fault) i tr)).m.mem current = token i := h.saved.active

theorem Outcome.table (h : Outcome i m fault tr) {a : Nat} (ha : TableByte t a) :
    Same ((save (install (sup fault) i tr)).m.mem a) (m a) := by
  apply h.same
  unfold TableByte at ha
  cases i <;> cases t <;> simp only [Outside, current, ServicePilotDenied.frame_val,
    ServicePilotDeniedB.frameB_val, Sys.KBootPages.root] at * <;> omega

private theorem reach_outside {a : Nat} (ha : Reach t a) (i : Bool) : Outside i a := by
  unfold Reach privateByte at ha
  cases i <;> cases t <;> simp only [Outside, current, ServicePilotDenied.frame_val,
    ServicePilotDeniedB.frameB_val, Sys.KBootPages.root] at * <;> omega

/-- Covers safe TLB hits as well as checked-image walks, under either root. -/
theorem Outcome.reach (h : Outcome i m fault tr) {a : Nat} (ha : Reach t a) :
    (save (install (sup fault) i tr)).m.mem a = m a :=
  h.unchanged a (reach_outside ha i) (fun c => reach_not_table ha c.table)

/-- Prefix in the same form as `ServicePilotDeliveredAD.prefix_primeADA/B`,
but with an arbitrary reference memory, in particular the unprimed one. -/
theorem Outcome.prefix (h : Outcome i m fault tr) (cert : Sys.KBootPages.accept b = true)
    (log : List Nat) (ok : ∀ p ∈ log, ∃ u k v, Walk b (Sys.KBootPages.root u) k v p) :
    log.map (save (install (sup fault) i tr)).m.mem = log.map m := by
  apply List.map_congr_left
  intro p hp
  obtain ⟨u, k, v, w⟩ := ok p hp
  exact h.reach (walk_reach (cert_check cert) w)

private theorem Outcome.prepend (h : Outcome i n fault tr) (e : Effects (ten i) m n) :
    Outcome i m fault tr :=
  ⟨h.saved, fun a ha => (h.same a ha).trans (e.same a),
    fun a ha off => (h.unchanged a ha off).trans (e.off a off)⟩

/-- The pushes have the same frame bound for either job. No table exception
is needed here: all of the save operands are supervisor write hits. -/
private theorem save_outside {y : XSt} (inc : Incoming y i) (a : Nat)
    (away : Outside i a) : (save y).m.mem a = y.m.mem a := by
  have sp : (cld y).r RSP = frame i + 120 := inc.sp
  have hits (k) (hk : k < regs.length) :
      Low.Hit (cld y).m ((cld y).r RSP - 8*(k+1)) true := by
    rw [sp]; change k < 15 at hk
    rw [show frame i + 120 - 8*(k+1) = frame i + (120-8*(k+1)) by omega]
    exact (operand_hits inc).2.2 true _ (by omega)
  obtain ⟨_, _, rest, _⟩ := Low.pushes regs (cld y) (by decide)
    (by rw [sp]; change 120 ≤ _; omega) hits
  apply rest
  rw [sp, show 8*regs.length = 120 by rfl]
  have := away.2
  omega

private structure Prepared (b : ByteArray) (i : Bool) (s : XSt) : Prop where
  ready : Ready b (ten i) s.m
  ctx : Context (sup s) i
  root : s.m.mem (token i + 8) = s.m.cr3
  peer : s.m.mem (token i + 16) = token (!i)

private theorem Input.prepare (h : Input b i x) : Prepared b i (primeAD i x) :=
  ⟨primeAD_ready h.ready h.cold i, primeAD_context h.ready h.cold i,
    primeAD_root h.ready i h.root, primeAD_peer h.ready i h.peer⟩

private theorem installed_outside (y : XSt) (i : Bool) (tr : Trap) (a : Nat)
    (ha : Outside i a) : (install y i tr).m.mem a = y.m.mem a := by
  cases i
  · exact ServicePilotDenied.install_mem y tr a ha.1 ha.2
  · exact ServicePilotDeniedB.install_memB y tr a ha.1 ha.2

private theorem finish_save (ctx : Context (sup fault) i)
    (rt : (sup fault).m.mem (token i + 8) = (sup fault).m.cr3)
    (pr : (sup fault).m.mem (token i + 16) = token (!i))
    (tr : Trap) : Outcome i fault.m.mem fault tr := by
  have inc : Incoming (install (sup fault) i tr) i := by
    cases i
    · exact (installed ctx rt pr tr).1
    · exact (ServicePilotDeniedB.installedB ctx rt pr tr).1
  have keep (a : Nat) (ha : Outside i a) : (save (install (sup fault) i tr)).m.mem a = fault.m.mem a := by
    exact (save_outside inc a ha).trans (installed_outside (sup fault) i tr a ha)
  refine ⟨save_correct inc, ?_, fun a ha _ => keep a ha⟩
  intro a ha; rw [keep a ha]; exact Same.refl _

private theorem Prepared.finish (h : Prepared b i s) (st : Low.Stable (sup s) (sup fault))
    (e : Effects (ten i) s.m.mem fault.m.mem) (tr : Trap) : Outcome i s.m.mem fault tr := by
  have ctx : Context (sup fault) i :=
    ⟨fun w => st.hit (h.ctx.stackPage w), fun j w => st.hit (h.ctx.jobs j w),
      fun w => st.hit (h.ctx.resultPage w)⟩
  have rt : (sup fault).m.mem (token i + 8) = (sup fault).m.cr3 :=
    (e.off _ (fun c => ServicePilotDeliveredAD.root_off i _ c.table)).trans
      (h.root.trans st.cr3.symm)
  have pr : (sup fault).m.mem (token i + 16) = token (!i) :=
    (e.off _ (fun c => ServicePilotDeliveredAD.peer_off i _ c.table)).trans h.peer
  exact (finish_save ctx rt pr tr).prepend e

/-- Actual user state after a denied attempt, before switching privilege.
The PSC may have filled, even though the TLB is unchanged. -/
structure Fault (b : ByteArray) (i : Bool) (x fault : XSt) : Prop where
  ready : Ready b (ten i) fault.m
  root : fault.m.mem (token i + 8) = fault.m.cr3
  peer : fault.m.mem (token i + 16) = token (!i)
  regs : fault.m.reg = x.m.reg
  tlb : fault.m.tlb = x.m.tlb
  same : SameMem fault.m.mem x.m.mem
  off : ∀ a, ¬ Cell (ten i) a → fault.m.mem a = x.m.mem a

private theorem fault_of_fill (h : Ready b (ten i) x.m)
    (root : x.m.mem (token i + 8) = x.m.cr3) (peer : x.m.mem (token i + 16) = token (!i))
    (regs : fault.m.reg = x.m.reg) (tl : fault.m.tlb = x.m.tlb)
    (cr : fault.m.cr3 = x.m.cr3) (cpl : fault.m.cpl = x.m.cpl) (va : Nat)
    (post : Effects (ten i) x.m.mem fault.m.mem ∧ fault.m.psc = fillPsc x.m va) :
    Fault b i x fault := by
  obtain ⟨e, cache⟩ := post
  refine ⟨⟨⟨h.live.certified, tables_preserved h.live.tables e.same,
      (show X86.root fault.m = X86.root x.m by simp only [X86.root, cr]).trans h.live.activeRoot⟩,
    pscSound_same (pscSound_fill h.psc va) e.same cr cache, ?_, cpl.trans h.user⟩,
    (e.off _ (fun c => ServicePilotDeliveredAD.root_off i _ c.table)).trans (root.trans cr.symm),
    (e.off _ (fun c => ServicePilotDeliveredAD.peer_off i _ c.table)).trans peer,
    regs, tl, e.same, e.off⟩
  constructor
  · intro v entry hit
    rw [tl] at hit
    exact h.tlb.globals v entry hit
  · intro v entry hit
    rw [tl, show pcid fault.m = pcid x.m by simp only [pcid, cr]] at hit
    exact h.tlb.localFrame v entry hit

theorem fault_data (h : Ready b (ten i) x.m)
    (root : x.m.mem (token i + 8) = x.m.cr3) (peer : x.m.mem (token i + 16) = token (!i))
    {op : Insn} {ra : Nat} {wr : Bool} (acc : target op = some (ra, wr))
    (deny : (xlate x.m (x.m.reg ra) wr).1 = none) : Fault b i x (access x op) := by
  obtain ⟨regs, tl, cr, cpl, _⟩ := ServicePilotDenied.denied_step h.live h.psc acc deny
  refine fault_of_fill h root peer regs tl cr cpl (x.m.reg ra) ?_
  have e := xlate_effects h (x.m.reg ra) wr
  cases op <;> simp only [target, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at acc
  all_goals obtain ⟨rfl, rfl⟩ := acc
  all_goals simp only [access, step]
  all_goals generalize xlate x.m _ _ = r at deny e ⊢
  all_goals rcases r with ⟨_ | pa, tl, c, mm⟩
  all_goals first | exact ⟨e, rfl⟩ | cases deny

theorem fault_fetch (h : Ready b (ten i) x.m)
    (root : x.m.mem (token i + 8) = x.m.cr3) (peer : x.m.mem (token i + 16) = token (!i))
    {rip : Nat} (deny : (fetchStep x.m rip).1 = none) : Fault b i x (fetchX x rip) := by
  obtain ⟨regs, tl, cr, cpl, _⟩ := ServicePilotDeliveredAD.fetch_fault h.live h.psc deny
  refine fault_of_fill h root peer regs tl cr cpl rip ?_
  have e := xfetch_effects h rip
  simp only [ServicePilotDeliveredAD.fetchX, fetchStep]
  generalize xfetch x.m rip = r at e ⊢
  rcases r with ⟨_ | pa, tl, c, mm⟩ <;> exact ⟨e, rfl⟩

/-- Only after the actual fault, prime the supervisor translations and save.
The reference memory precedes both the fault and the four fills. -/
theorem Fault.outcome (h : Fault b i x fault) (ctx : Context (sup (primeAD i fault)) i)
    (tr : Trap) : Outcome i x.m.mem (primeAD i fault) tr := by
  have e : Effects (ten i) x.m.mem fault.m.mem := ⟨h.same, h.off⟩
  exact (finish_save ctx (primeAD_root h.ready i h.root) (primeAD_peer h.ready i h.peer) tr).prepend
    (e.trans (prime_effects h.ready i))

private theorem Prepared.data (h : Prepared b i s) {op : Insn} {ra : Nat} {wr : Bool}
    (acc : target op = some (ra, wr)) (deny : (xlate s.m (s.m.reg ra) wr).1 = none)
    (tr : Trap) : Outcome i s.m.mem (access s op) tr := by
  apply h.finish (access_stable h.ready acc deny).1
  have f := fault_data h.ready h.root h.peer acc deny
  exact ⟨f.same, f.off⟩

private theorem Prepared.fetch (h : Prepared b i s) {rip : Nat}
    (deny : (fetchStep s.m rip).1 = none) (tr : Trap) : Outcome i s.m.mem (fetchX s rip) tr := by
  apply h.finish (fetch_stable h.ready deny).1
  have f := fault_fetch h.ready h.root h.peer deny
  exact ⟨f.same, f.off⟩

/-! ## Even the terminal denial premise can be taken on the raw state

Priming can displace an old safe user TLB hit. We need only the implication
from denied to denied, not equality of arbitrary translation outcomes. -/

private theorem walk_leaf_same (va : Nat) : ∀ l base w u nx m n, SameMem m n →
    (walkL va l base w u nx m).1 = (walkL va l base w u nx n).1
  | 0, base, w, u, nx, m, n, h => by
    have e := h (base + idx va 0)
    rw [walkL, walkL]
    simp only [same_present e, same_nb e, same_w e, same_u e, same_g e, same_xd e, same_pk e]
    split <;> rfl
  | l+1, base, w, u, nx, m, n, h => by
    let a := base + idx va (l+1)
    have e := h (base + idx va (l+1))
    have big : m a % 2^52 / 2^(12+9*(l+1)) = n a % 2^52 / 2^(12+9*(l+1)) := by
      rw [show 12+9*(l+1) = 7 + (5+9*(l+1)) by omega, Nat.pow_add]
      exact same_big e _
    unfold a at big
    rw [walkL, walkL]
    simp only [same_present e, same_ps e, same_nb e, same_w e, same_u e, same_g e,
      same_xd e, same_pk e, big]
    split
    · split
      · rfl
      · apply walk_leaf_same va l
        exact (sameMem_upd m a _ (same_setA _)).trans (h.trans
          (fun p => (sameMem_upd n a _ (same_setA _) p).symm))
    · rfl

private theorem prime_leaf (i : Bool) (x : XSt) (va : Nat) :
    (walkFrom (primeAD i x).m va).1 = (walkFrom x.m va).1 :=
  walk_leaf_same va _ _ _ _ _ _ _ (primeAD_same i x)

/-- A changed lookup is a dirty, supervisor-only entry below 2 MiB. -/
private def Restricts (r s : MSt) : Prop := ∀ v,
  look s.tlb (pcid s) v = look r.tlb (pcid r) v ∨
  ∃ e, look s.tlb (pcid s) v = some e ∧ uBit e = false ∧ dBit e = true ∧ v < 512

private theorem Restricts.fill {r s : MSt} (old : Restricts r s) (live : Live b t s)
    (cold : ∀ k key, s.psc (pcid s) k key = none) (cpl : s.cpl ≠ 3)
    {va : Nat} (low : va < 2^21) : Restricts r (fillAD s va true) := by
  obtain ⟨a, hw⟩ := ServicePilotSupContext.low_walk live cold low
  obtain ⟨_, u, d, _⟩ := ServicePilotSupContext.enc_low va a low
  have tl : (fillAD s va true).tlb = fun q v => if q = pcid s ∧ v = vpn va then
      some (X86.enc (ServicePilotSupContext.lowLeaf va a) true) else s.tlb q v :=
    ServicePilotSupContext.fill_tlb hw cpl
  intro v
  rw [show pcid (fillAD s va true) = pcid s from rfl, tl]
  by_cases eq : v = vpn va
  · refine Or.inr ⟨_, by simp [look, eq], u, d, ?_⟩
    rw [eq]; unfold vpn; change va < 2097152 at low; omega
  · simpa only [look, eq, and_false, ite_false] using old v

private theorem Input.restricts (h : Input b i x) : Restricts x.m (primeAD i x).m := by
  obtain ⟨a, c, d, e⟩ := ServicePilotSupContext.lows i
  have live : Live b (ten i) (supM x.m) :=
    ⟨h.ready.live.certified, h.ready.live.tables, h.ready.live.activeRoot⟩
  have cpl : (supM x.m).cpl ≠ 3 := by simp [supM]
  have l₁ := fillAD_live live (BootWrapped.stack i) true
  have l₂ := fillAD_live l₁ (8*slot false) true
  have l₃ := fillAD_live l₂ (8*slot true) true
  have r : Restricts x.m (supM x.m) := fun _ => Or.inl rfl
  exact ((((r.fill live h.cold cpl a).fill l₁ h.cold cpl c).fill l₂ h.cold cpl d).fill
    l₃ h.cold cpl e)

theorem Input.prime_data (h : Input b i x) {va : Nat} {wr : Bool}
    (deny : (xlate x.m va wr).1 = none) : (xlate (primeAD i x).m va wr).1 = none := by
  have user : (primeAD i x).m.cpl = 3 := h.ready.user
  by_cases hk : KBASE ≤ va
  · exact ServicePilotDeniedB.faults_kbase _ wr user hk
  rcases h.restricts (vpn va) with eq | ⟨v, eq, u, d, _⟩
  · have hit : hitOk (primeAD i x).m va wr = hitOk x.m va wr := by simp only [hitOk, eq]
    by_cases hh : hitOk x.m va wr = true
    · simp only [xlate, hk, ite_false, hit, hh, ite_true, eq] at deny ⊢
      exact deny
    · rw [xlate, ite_eq_right hk, ite_eq_right hh, ServicePilotFetchResidue.xmiss_fst] at deny
      rw [xlate, ite_eq_right hk, hit, ite_eq_right hh, ServicePilotFetchResidue.xmiss_fst,
        prime_leaf]
      exact deny
  · simp [xlate, hk, hitOk, eq, d, allowed, user, u]

private theorem fetch_none (r : MSt) (rip : Nat) :
    (fetchStep r rip).1 = none ↔ (xfetch r rip).1 = none := by
  unfold fetchStep
  generalize xfetch r rip = v
  rcases v with ⟨_ | p, tl, c, mm⟩ <;> simp

theorem Input.prime_fetch (h : Input b i x) {rip : Nat}
    (deny : (fetchStep x.m rip).1 = none) : (fetchStep (primeAD i x).m rip).1 = none := by
  have user : (primeAD i x).m.cpl = 3 := h.ready.user
  by_cases hk : KBASE ≤ rip
  · exact ServicePilotDeliveredAD.fetch_kbase _ user hk
  rw [fetch_none] at deny ⊢
  rcases h.restricts (vpn rip) with eq | ⟨v, eq, u, _, _⟩
  · cases hit : look x.m.tlb (pcid x.m) (vpn rip) <;>
      simp only [xfetch, hk, ite_false, eq, hit, ServicePilotFetchResidue.fmiss_fst,
        prime_leaf] at deny ⊢ <;> exact deny
  · simp [xfetch, hk, eq, fetchAllowed, user, u]

/-- Both tenants. Denial, token agreement and reference memory all refer to
`x`, before any supervisor fills. Covers `ld` and `st`. -/
theorem denied_data (h : Input b i x) {op : Insn} {ra : Nat} {wr : Bool}
    (acc : target op = some (ra, wr)) (deny : (xlate x.m (x.m.reg ra) wr).1 = none)
    (tr : Trap) : Outcome i x.m.mem (access (primeAD i x) op) tr :=
  (h.prepare.data acc (h.prime_data deny) tr).prepend (prime_effects h.ready i)

/-- The same unprimed statement for an instruction-fetch fault. -/
theorem denied_fetch (h : Input b i x) {rip : Nat} (deny : (fetchStep x.m rip).1 = none)
    (tr : Trap) : Outcome i x.m.mem (fetchX (primeAD i x) rip) tr :=
  (h.prepare.fetch (h.prime_fetch deny) tr).prepend (prime_effects h.ready i)

theorem prefix_data (h : Input b i x) {op : Insn} {ra : Nat} {wr : Bool}
    (acc : target op = some (ra, wr)) (deny : (xlate x.m (x.m.reg ra) wr).1 = none)
    (tr : Trap) (log : List Nat) (ok : ∀ p ∈ log, ∃ u k v, Walk b (Sys.KBootPages.root u) k v p) :
    log.map (save (install (sup (access (primeAD i x) op)) i tr)).m.mem = log.map x.m.mem :=
  (denied_data h acc deny tr).prefix h.ready.live.certified log ok

theorem prefix_fetch (h : Input b i x) {rip : Nat} (deny : (fetchStep x.m rip).1 = none)
    (tr : Trap) (log : List Nat) (ok : ∀ p ∈ log, ∃ u k v, Walk b (Sys.KBootPages.root u) k v p) :
    log.map (save (install (sup (fetchX (primeAD i x) rip)) i tr)).m.mem = log.map x.m.mem :=
  (denied_fetch h deny tr).prefix h.ready.live.certified log ok

/-! ## Successful accesses between priming and the terminal attempt -/

/-- A usable cached write translation is never displaced: at that VPN a data
access hits (even a write), and a fetch also hits. Other VPNs are disjoint. -/
private def Keeps (s : MSt) (tl : Nat → Nat → Option Nat) : Prop :=
  ∀ v e, look s.tlb (pcid s) v = some e → dBit e = true → look tl (pcid s) v = some e

private theorem keeps_data (r : MSt) (va : Nat) (wr : Bool) :
    Keeps r (xlate r va wr).2.1 := by
  intro v e hit dirty
  unfold xlate; split
  · exact hit
  · split
    · exact hit
    · next miss =>
      have ne : v ≠ vpn va := by
        rintro rfl; apply miss; simp [hitOk, hit, dirty]
      cases h : (walkFrom r va).1 with
      | none => simpa only [xmiss, h] using hit
      | some L =>
        simp only [xmiss, h]; split
        · simpa only [look, ne, and_false, ite_false] using hit
        · exact hit

private theorem keeps_fetch (r : MSt) (va : Nat) : Keeps r (xfetch r va).2.1 := by
  intro v e hit _
  unfold xfetch; split
  · exact hit
  · split
    · exact hit
    · next miss =>
      have ne : v ≠ vpn va := by rintro rfl; rw [miss] at hit; cases hit
      cases h : (walkFrom r va).1 with
      | none => simpa only [fmiss, h] using hit
      | some L =>
        simp only [fmiss, h]; split
        · simpa only [look, ne, and_false, ite_false] using hit
        · exact hit

private theorem fetch_safe {r : MSt} (h : Ready b t r) (va : Nat) :
    BootCache.Safe t { r with tlb := (xfetch r va).2.1 } := by
  unfold xfetch; split
  · exact h.tlb
  · split
    · exact h.tlb
    · cases hw : (walkFrom r va).1 with
      | none => simpa only [fmiss, hw] using h.tlb
      | some L =>
        simp only [fmiss, hw]; split
        · next ok =>
          have img := walkFrom_image h.live h.psc va L hw
            (ServicePilotFetchResidue.fetch_user h.user ok)
          simp only [img.noGlobal, Bool.false_eq_true, ite_false]
          constructor
          · intro v e he
            have pn : GTAG ≠ pcid r := by
              have := Nat.mod_lt r.cr3 (by decide : 0 < 4096)
              unfold GTAG pcid; omega
            change (if GTAG = pcid r ∧ v = vpn va then _ else r.tlb GTAG v) = some e at he
            simp only [pn, false_and, ite_false] at he
            exact h.tlb.globals v e he
          · intro v e he user
            change (if pcid r = pcid r ∧ v = vpn va then _ else r.tlb (pcid r) v) = some e at he
            split at he
            · cases he; exact img.cache_safe _
            · exact h.tlb.localFrame v e he user
        · exact h.tlb

private theorem fetch_ready {r : MSt} (h : Ready b t r) (va : Nat) :
    Ready b t (fetchStep r va).2 := by
  have e := xfetch_effects h va
  have safe := fetch_safe h va
  unfold fetchStep
  generalize xfetch r va = q at e safe ⊢
  rcases q with ⟨_ | p, tl, c, mm⟩ <;>
    exact ⟨⟨h.live.certified, tables_preserved h.live.tables e.same, h.live.activeRoot⟩,
      pscSound_same (pscSound_fill h.psc va) e.same rfl rfl,
      ⟨safe.globals, safe.localFrame⟩, h.user⟩

private def retlb (s : XSt) (tl : Nat → Nat → Option Nat) : XSt :=
  { s with m := { s.m with tlb := tl } }

private theorem Keeps.context {tl} (keep : Keeps s.m tl) (ctx : Context (sup s) i) :
    Context (retlb (sup s) tl) i := by
  have transfer (a : Nat) (both : ∀ w, Low.Hit (sup s).m a w) (w : Bool) :
      Low.Hit (retlb (sup s) tl).m a w := by
    obtain ⟨_, f, lookF, dirty, _⟩ := both true
    obtain ⟨lo, e, lookE, d, ok, pa⟩ := both w
    rw [lookE] at lookF
    have eq := Option.some.inj lookF
    subst f
    exact ⟨lo, e, keep _ _ lookE dirty, d, ok, pa⟩
  exact ⟨transfer _ ctx.stackPage, fun j => transfer _ (ctx.jobs j), transfer _ ctx.resultPage⟩

private theorem Prepared.advance {y : XSt} (h : Prepared b i s) (r : Ready b (ten i) y.m)
    (keep : Keeps s.m y.m.tlb) (st : Low.Stable (retlb (sup s) y.m.tlb) (sup y))
    (mem : ∀ a, ¬ Cell (ten i) a → ¬ privateByte (ten i) a → y.m.mem a = s.m.mem a) :
    Prepared b i y := by
  have ctx := keep.context h.ctx
  refine ⟨r, ⟨fun w => st.hit (ctx.stackPage w), fun j w => st.hit (ctx.jobs j w),
    fun w => st.hit (ctx.resultPage w)⟩, ?_, ?_⟩
  · refine (mem _ (fun c => ServicePilotDeliveredAD.root_off i _ c.table) ?_).trans
      (h.root.trans st.cr3.symm)
    cases i <;> simp [ten, privateByte, Sys.KBootPages.root, token]
  · refine (mem _ (fun c => ServicePilotDeliveredAD.peer_off i _ c.table) ?_).trans h.peer
    cases i <;> simp [ten, privateByte, Sys.KBootPages.root, token]

private theorem Prepared.load (h : Prepared b i s) (rd ra : Nat) :
    Prepared b i (access s (.ld rd ra)) ∧
    Effects (ten i) s.m.mem (access s (.ld rd ra)).m.mem := by
  have r := h.ready.load rd ra
  have e := xlate_effects h.ready (s.m.reg ra) false
  have k := keeps_data s.m (s.m.reg ra) false
  simp only [access, step] at r ⊢
  generalize xlate s.m (s.m.reg ra) false = q at r e k ⊢
  rcases q with ⟨_ | p, tl, c, mm⟩ <;>
    exact ⟨h.advance r k ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (fun a ha _ => e.off a ha), e⟩

private theorem Prepared.store (h : Prepared b i s) {ra rs p : Nat}
    (ok : (xlate s.m (s.m.reg ra) true).1 = some p) :
    privateByte (ten i) p ∧ Prepared b i (access s (.st ra rs)) ∧
    Effects (ten i) (X86.upd s.m.mem p (s.m.reg rs)) (access s (.st ra rs)).m.mem := by
  have low : s.m.reg ra < KBASE := by
    apply Nat.lt_of_not_le; intro hk
    rw [ServicePilotDeniedB.faults_kbase _ true h.ready.user hk] at ok; cases ok
  have own := BootCacheData.write_private h.ready low ok
  have r := BootCacheData.Ready.store h.ready ra rs low
  have e := xlate_effects h.ready (s.m.reg ra) true
  have k := keeps_data s.m (s.m.reg ra) true
  simp only [access, step] at r ⊢
  generalize xlate s.m (s.m.reg ra) true = q at r e k ok ⊢
  rcases q with ⟨_ | p', tl, c, mm⟩
  · cases ok
  · cases ok
    refine ⟨own, h.advance r k ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ?_, e.upd _ _⟩
    intro a ha other
    have ne : a ≠ p := by rintro rfl; exact other own
    exact (ite_eq_right ne).trans (e.off a ha)

private theorem Prepared.fetched (h : Prepared b i s) (rip : Nat) :
    Prepared b i (fetchX s rip) ∧ Effects (ten i) s.m.mem (fetchX s rip).m.mem := by
  have r := fetch_ready h.ready rip
  have e := xfetch_effects h.ready rip
  have k := keeps_fetch s.m rip
  simp only [ServicePilotDeliveredAD.fetchX, fetchStep] at r ⊢
  generalize xfetch s.m rip = q at r e k ⊢
  rcases q with ⟨_ | p, tl, c, mm⟩ <;>
    exact ⟨h.advance r k ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (fun a ha _ => e.off a ha), e⟩

/-- A chronological prefix of actual successful access steps, recording the
physical targets (including hits), and separately the committed stores and
their payloads at the time of execution. No new fills are inserted between
steps except those performed by `step`/`fetchStep` themselves. -/
inductive Successful (initial : XSt) : XSt → List Nat → List (Nat × Nat) → Prop where
  | nil : Successful initial initial [] []
  | load {s log writes ra p} (rd : Nat) (pre : Successful initial s log writes)
      (ok : (xlate s.m (s.m.reg ra) false).1 = some p) :
      Successful initial (access s (.ld rd ra)) (log ++ [p]) writes
  | store {s log writes ra p} (rs : Nat) (pre : Successful initial s log writes)
      (ok : (xlate s.m (s.m.reg ra) true).1 = some p) :
      Successful initial (access s (.st ra rs)) (log ++ [p]) (writes ++ [(p, s.m.reg rs)])
  | fetch {s log writes rip p} (pre : Successful initial s log writes)
      (ok : (xfetch s.m rip).1 = some p) :
      Successful initial (fetchX s rip) (log ++ [p]) writes

/-- Replay *only* explicit store payloads, last write wins. -/
def replay (m : Nat → Nat) (writes : List (Nat × Nat)) : Nat → Nat :=
  writes.foldl (fun n w => X86.upd n w.1 w.2) m

variable {log : List Nat} {writes : List (Nat × Nat)}

private structure Running (b : ByteArray) (i : Bool) (x s : XSt) (log : List Nat)
    (writes : List (Nat × Nat)) : Prop where
  state : Prepared b i s
  effects : Effects (ten i) (replay x.m.mem writes) s.m.mem
  targets : ∀ p ∈ log, Reach (ten i) p
  stores : ∀ w ∈ writes, privateByte (ten i) w.1

private theorem snoc {α : Type} {P : α → Prop} {l : List α} {p : α}
    (prior : ∀ q ∈ l, P q) (last : P p) : ∀ q ∈ l ++ [p], P q := by
  intro q hq
  rcases List.mem_append.mp hq with h | h
  · exact prior q h
  · rw [List.mem_singleton.mp h]; exact last

private theorem Successful.run (h : Input b i x) (pre : Successful (primeAD i x) s log writes) :
    Running b i x s log writes := by
  induction pre with
  | nil => exact ⟨h.prepare, prime_effects h.ready i, by simp, by simp⟩
  | load rd _ ok ih =>
    obtain ⟨r, e⟩ := ih.state.load rd _
    exact ⟨r, ih.effects.trans e, snoc ih.targets (xlate_reach ih.state.ready ok), ih.stores⟩
  | store rs _ ok ih =>
    obtain ⟨own, r, e⟩ := ih.state.store (rs := rs) ok
    refine ⟨r, ?_, snoc ih.targets (Or.inr own), snoc ih.stores own⟩
    simp only [replay, List.foldl_append, List.foldl]
    exact (ih.effects.upd _ _).trans e
  | fetch _ ok ih =>
    obtain ⟨r, e⟩ := ih.state.fetched _
    exact ⟨r, ih.effects.trans e, snoc ih.targets (fetch_reach ih.state.ready ok), ih.stores⟩

/-- Both comparisons are useful. The denial preserves the preterminal values
of all successful targets, including stores. Relative to the unprimed input,
only the recorded stores must first be replayed (`replay m [] = m`). This is
readback of the final values, not a claim that a later store cannot overwrite
the result of an earlier access. -/
structure AfterPrefix (i : Bool) (x s : XSt) (log : List Nat) (writes : List (Nat × Nat))
    (fault : XSt) (tr : Trap) : Prop where
  terminal : Outcome i s.m.mem fault tr
  original : Outcome i (replay x.m.mem writes) fault tr
  stores : ∀ w ∈ writes, privateByte (ten i) w.1
  preserved : log.map (save (install (sup fault) i tr)).m.mem = log.map s.m.mem
  readback : log.map (save (install (sup fault) i tr)).m.mem = log.map (replay x.m.mem writes)

private theorem Running.finish (r : Running b i x s log writes) (o : Outcome i s.m.mem fault tr) :
    AfterPrefix i x s log writes fault tr := by
  have raw := o.prepend r.effects
  exact ⟨o, raw, r.stores, List.map_congr_left (fun p hp => o.reach (r.targets p hp)),
    List.map_congr_left (fun p hp => raw.reach (r.targets p hp))⟩

/-- Neither cold PSC nor a new supervisor priming is required after the prefix. -/
theorem data_after (h : Input b i x) (pre : Successful (primeAD i x) s log writes)
    {op : Insn} {ra : Nat} {wr : Bool} (acc : target op = some (ra, wr))
    (deny : (xlate s.m (s.m.reg ra) wr).1 = none) (tr : Trap) :
    AfterPrefix i x s log writes (access s op) tr := by
  have r := pre.run h
  exact r.finish (r.state.data acc deny tr)

theorem fetch_after (h : Input b i x) (pre : Successful (primeAD i x) s log writes)
    {rip : Nat} (deny : (fetchStep s.m rip).1 = none) (tr : Trap) :
    AfterPrefix i x s log writes (fetchX s rip) tr := by
  have r := pre.run h
  exact r.finish (r.state.fetch deny tr)

private theorem replay_off {a : Nat} (off : ∀ w ∈ writes, a ≠ w.1) :
    replay m writes a = m a := by
  induction writes generalizing m with
  | nil => rfl
  | cons w ws ih =>
    change replay (X86.upd m w.1 w.2) ws a = _
    rw [ih (fun u hu => off u (List.mem_cons_of_mem w hu))]
    exact ite_eq_right (off w (by simp))

theorem AfterPrefix.table (h : AfterPrefix i x s log writes fault tr) {a : Nat}
    (ha : TableByte t a) : Same ((save (install (sup fault) i tr)).m.mem a) (x.m.mem a) := by
  have off : ∀ w ∈ writes, a ≠ w.1 := by
    rintro w hw rfl
    exact reach_not_table (t := ten i) (Or.inr (h.stores w hw)) ha
  refine (h.original.table ha).trans ?_
  rw [replay_off off]
  exact Same.refl _

theorem AfterPrefix.unchanged (h : AfterPrefix i x s log writes fault tr) {a : Nat}
    (away : Outside i a) (off : ¬ Cell (ten i) a) (nostore : ∀ w ∈ writes, a ≠ w.1) :
    (save (install (sup fault) i tr)).m.mem a = x.m.mem a :=
  (h.original.unchanged a away off).trans (replay_off nostore)

/-! ## Concrete instances on the shipped pilot -/

theorem pilot_input (i : Bool) : Input pilot i (raw i) :=
  ⟨raw_ready i, raw_cold i, raw_root i, raw_peer i⟩

/-- The witnesses do not have any supervisor hits to begin with. -/
theorem pilot_unprimed (i : Bool) : ¬ Context (raw i) i ∧ ¬ Context (sup (raw i)) i := by
  refine ⟨ServicePilotContextB.no_context (raw_ready i).tlb (raw_ready i).user i, ?_⟩
  intro ctx
  obtain ⟨_, e, hit, _⟩ := ctx.resultPage true
  change (none : Option Nat) = some e at hit
  cases hit

theorem pilot_data (i : Bool) (tr : Trap) :
    Outcome i (raw i).m.mem (access (primeAD i (raw i)) (.ld 0 0)) tr ∧
    Outcome i (raw i).m.mem (access (primeAD i (raw i)) (.st 0 0)) tr := by
  have deny (wr : Bool) : (xlate (raw i).m ((raw i).m.reg 0) wr).1 = none :=
    ServicePilotDeniedB.faults_kbase _ wr (raw_ready i).user (Nat.le_refl _)
  exact ⟨denied_data (pilot_input i) ld_target (deny false) tr,
    denied_data (pilot_input i) rfl (deny true) tr⟩

theorem pilot_fetch (i : Bool) (tr : Trap) :
    Outcome i (raw i).m.mem (fetchX (primeAD i (raw i)) KBASE) tr :=
  denied_fetch (pilot_input i)
    (ServicePilotDeliveredAD.fetch_kbase _ (raw_ready i).user (Nat.le_refl _)) tr

/-- One upper link of the walk to the shared code page. A updates may be
ignored for the *leaf* calculation, not for the step's memory effect. -/
private theorem code_next (l base q : Nat) (m : Nat → Nat) (small : q < 512)
    (h : Same (m (base + idx 0x200000 (l+1))) (q*4096 + 7)) :
    (walkL 0x200000 (l+1) base true true false m).1 =
      (walkL 0x200000 l (q*4096) true true false m).1 := by
  let e := m (base + idx 0x200000 (l+1))
  have bits : present e = true ∧ psBit e = false ∧ nextBase e = q*4096 ∧
      wBit e = true ∧ uBit e = true ∧ xdBit e = false := by
    unfold e
    rw [same_present h, same_ps h, same_nb h, same_w h, same_u h, same_xd h]
    simp only [present, psBit, nextBase, wBit, uBit, xdBit, p52, p63,
      decide_eq_true_eq, decide_eq_false_iff_not]
    omega
  unfold e at bits
  obtain ⟨pr, ps, nb, w, u, nx⟩ := bits
  rw [ServicePilotSupContext.walkL_next _ _ _ _ _ _ _ pr (by simp [ps]), nb, w, u, nx]
  exact walk_leaf_same _ _ _ _ _ _ _ _ (sameMem_upd _ _ _ (same_setA _))

private theorem code_walk {r : MSt} (h : Live b t r)
    (cold : ∀ k key, r.psc (pcid r) k key = none) :
    (walkFrom r 0x200000).1 = some ⟨0x200000, false, true, false,
      (Sys.KBootPages.root t + 3)*4096, false, 0⟩ := by
  let R := Sys.KBootPages.root t
  have small : R < 300 := by cases t <;> decide
  have e₀ := live_expected h t 0 0 (by decide) (by decide)
  have e₁ := live_expected h t 1 0 (by decide) (by decide)
  have e₂ := live_expected h t 2 1 (by decide) (by decide)
  have e₃ : Same (r.mem ((R+3)*4096 + idx 0x200000 0)) 0x200005 :=
    live_expected h t 3 0 (by decide) (by decide)
  simp only [walkFrom, X86.start, cold, h.activeRoot]
  rw [code_next 2 (R*4096) (R+1) _ (by omega) e₀,
      code_next 1 ((R+1)*4096) (R+2) _ (by omega) e₁,
      code_next 0 ((R+2)*4096) (R+3) _ (by omega) e₂, walkL]
  simp only [same_present e₃, same_nb e₃, same_w e₃, same_u e₃, same_g e₃,
    same_xd e₃, same_pk e₃]
  simp only [show present 0x200005 = true by decide, ite_true,
    show idx 0x200000 0 = 0 by decide, Nat.add_zero]
  rfl

/-- A nonempty checked log for `prefix_data` and `prefix_fetch`: either
tenant can read the shared page through a real successful miss. -/
theorem pilot_walk (i : Bool) :
    Walk pilot (Sys.KBootPages.root (ten i)) .read 0x200000 0x200000 := by
  have r := raw_ready i
  apply xmiss_walk r.live r.psc r.user 0x200000 false 0x200000
  rw [ServicePilotFetchResidue.xmiss_fst, code_walk r.live (raw_cold i)]
  simp [allowed, r.user, show (raw i).m.pkru = 0 from rfl]

/-- The first fetch of user code on either pilot really walks to 0x200000.
The supervisor fills did not insert a hit for that VPN. -/
theorem pilot_code (i : Bool) :
    (xfetch (primeAD i (raw i)).m 0x200000).1 = some 0x200000 := by
  have miss : look (primeAD i (raw i)).m.tlb (pcid (primeAD i (raw i)).m) (vpn 0x200000) = none := by
    rcases (pilot_input i).restricts (vpn 0x200000) with eq | ⟨_, _, _, _, lo⟩
    · exact eq
    · exact absurd lo (by decide)
  have user := (pilot_input i).prepare.ready.user
  have allow : fetchAllowed (primeAD i (raw i)).m true false = true := by
    simp [fetchAllowed, user]
  simp only [xfetch, show ¬ KBASE ≤ 0x200000 by decide, ite_false, miss,
    ServicePilotFetchResidue.fmiss_fst, prime_leaf, code_walk (raw_ready i).live (raw_cold i),
    allow, ite_true]

private theorem fetch_reg (r : MSt) (rip : Nat) : (fetchStep r rip).2.reg = r.reg := by
  unfold fetchStep
  generalize xfetch r rip = q
  rcases q with ⟨_ | p, tl, c, mm⟩ <;> rfl

private theorem code_prefix (h : Input b i x) (high : KBASE ≤ x.m.reg 0)
    (ok : (xfetch (primeAD i x).m 0x200000).1 = some 0x200000) (tr : Trap) :
    let start := primeAD i x
    let s := fetchX start 0x200000
    Successful start s [0x200000] [] ∧
    (fetchStep start.m 0x200000).1 = some (x.m.mem 0x200000) ∧
    AfterPrefix i x s [0x200000] [] (access s (.ld 0 0)) tr ∧
    AfterPrefix i x s [0x200000] [] (fetchX s KBASE) tr := by
  dsimp only
  have pre := Successful.fetch .nil ok
  have user := (pre.run h).state.ready.user
  have hi : KBASE ≤ (fetchX (primeAD i x) 0x200000).m.reg 0 := by
    change KBASE ≤ (fetchStep (primeAD i x).m 0x200000).2.reg 0
    rw [fetch_reg]; exact high
  obtain ⟨word, _, _, off⟩ := ServicePilotFetchResidue.fetch_reads h.prepare.ready _ ok
  exact ⟨pre, word.trans (congrArg some (ServicePilotDeliveredAD.primeAD_off h.ready i off)),
    data_after h pre ld_target (ServicePilotDeniedB.faults_kbase _ false user hi) tr,
    fetch_after h pre (ServicePilotDeliveredAD.fetch_kbase _ user (Nat.le_refl _)) tr⟩

/-- Nonempty prefix, real fetched word, and both terminal paths. The initial
state, actual code access and ensuing denials have no free premises. -/
theorem pilot_prefix (i : Bool) (tr : Trap) :
    let x := raw i
    let start := primeAD i x
    let s := fetchX start 0x200000
    Successful start s [0x200000] [] ∧
    (fetchStep start.m 0x200000).1 = some (x.m.mem 0x200000) ∧
    AfterPrefix i x s [0x200000] [] (access s (.ld 0 0)) tr ∧
    AfterPrefix i x s [0x200000] [] (fetchX s KBASE) tr :=
  code_prefix (pilot_input i) (Nat.le_refl _) (pilot_code i) tr

end FormLang.Architecture.ServicePilotRawDenied
