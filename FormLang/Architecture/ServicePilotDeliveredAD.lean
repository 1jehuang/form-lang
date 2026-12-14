import FormLang.Architecture.ServicePilotFetchResidue
import FormLang.Architecture.ServicePilotTlbProject

/-! Delivery theorems over `ServicePilotFetchResidue.primeAD` (supervisor fills
that keep the walk's A/D memory writes), and delivery of a faulting fetch.

Restates `ServicePilotSupContext.delivered_primedA/B` and `prefix_primedA/B`
with `prime` replaced by `primeAD`.

* `fillAD_off`, `ctxFillAD_off`: the fills write only inside table windows, so
  any address off both tenants' table pages keeps its value. Hence the root and
  peer premises can still be stated on the unprimed `x` (`primeAD_off`).
* `deliverA_of`, `deliverB_of`: the delivery argument of
  `delivered_writesSupA` / `ServicePilotContextB.delivered_writesSup`,
  factored over any faulting step `s ⟶ s'` that is `Low.Stable` in the
  ring-0 view and writes only table bytes of `t`.
* `delivered_primeADA/B`: delivery for a denied data access from
  `primeAD i x`. Memory off `Writable` equals the primed memory, which itself
  is `SameMem` to `x.m.mem` (differs only in A/D bits, `primeAD_same`).
  `prefix_primeADA/B`: table-word prefixes are unchanged relative to the
  primed state.
* `fetch_fault`: a faulting `fetchStep` keeps TLB, CR3, CPL, SMAP, AC, PKRU
  and writes only table bytes. `delivered_fetchA/B`, `prefix_fetchA/B`:
  a faulting fetch from `primeAD i x` is delivered by the same
  `install`/`save` path with the same conclusions.
* Non-vacuity on the shipped `pilot`: `witAD i = primeAD i (raw i)`;
  `witAD_premises` (Ready, `Context (sup _)`, not `Context` at CPL3, load
  denial, fetch fault at KBASE, root, peer) and `witAD_delivered*`.

Gaps: as in `ServicePilotSupContext`, the fills are placed before the user
step with no TLB eviction between; the CPL switch on delivery and which
kernel instruction performs the fills are not modeled. The fetch model is
`ServicePilotFetchResidue.fetchStep` (shared I/D TLB assumption). -/
namespace FormLang.Architecture.ServicePilotDeliveredAD
open X86 X86.Ni Sys.KBootPages BootCacheLive
open Backend.X64 Backend.X64.Dispatch BootPair BootInterrupt
open ServicePilotDenied (TableByte target access Writable install_mem frame_val
  walk_not_writable walkFrom_writes)
open ServicePilotDeniedB (WritableB install_memB frameB_val walk_not_writableB)
open ServicePilotContextB (sup deliveredSupB)
open ServicePilotSupContext (supM deliveredSupA raw ten raw_ready raw_cold raw_root raw_peer
  ld_target)
open ServicePilotFetchResidue (fillAD ctxFillAD primeAD fetchStep xfetch fmiss fillAD_live
  fillAD_same primeAD_ready primeAD_context primeAD_same)
open ServicePilotWitnessElf (pilot)

/-! ## The A/D fills touch only table windows -/

/-- Off both tenants' table pages. -/
def OffTables (a : Nat) : Prop := ∀ u, ¬ TableByte u a

theorem win_table {a : Nat} (w : ServicePilotTlbProject.Win a) : ∃ u, TableByte u a := by
  obtain ⟨u, l, i, hl, hi, rfl⟩ := w
  refine ⟨u, ?_⟩
  unfold TableByte ServicePilotTlbReuse.tbase
  omega

theorem fillAD_off {b : ByteArray} {t : Tenant} {s : MSt} (live : Live b t s) (psc : PscSound s)
    (va : Nat) (wr : Bool) {a : Nat} (off : OffTables a) : (fillAD s va wr).mem a = s.mem a := by
  have ww := walkFrom_writes live psc va a
  have wa := ServicePilotTlbProject.walkFrom_addr live psc va
  change (xmiss s va wr).2.2.2 a = s.mem a
  unfold xmiss
  generalize walkFrom s va = r at ww wa ⊢
  rcases r with ⟨_ | L, c, m⟩
  · exact ww.resolve_right (off t)
  · dsimp only at ww wa ⊢
    have ne : a ≠ L.addr := by
      rintro rfl; obtain ⟨u, hu⟩ := win_table (wa L rfl); exact off u hu
    split
    · cases wr
      · exact ww.resolve_right (off t)
      · simp only [ite_true, upd, ne, ite_false]; exact ww.resolve_right (off t)
    · exact ww.resolve_right (off t)

theorem fillAD_psc {s : MSt} (psc : PscSound s) (va : Nat) (wr : Bool) :
    PscSound (fillAD s va wr) :=
  pscSound_same psc (fillAD_same s va wr) rfl rfl

theorem ctxFillAD_off {b : ByteArray} {t : Tenant} {m : MSt} (live : Live b t m)
    (psc : PscSound m) (i : Bool) {a : Nat} (off : OffTables a) :
    (ctxFillAD i m).mem a = m.mem a := by
  have f1 := fillAD_live live (BootWrapped.stack i) true
  have f2 := fillAD_live f1 (8*slot false) true
  have f3 := fillAD_live f2 (8*slot true) true
  have p1 := fillAD_psc psc (BootWrapped.stack i) true
  have p2 := fillAD_psc p1 (8*slot false) true
  have p3 := fillAD_psc p2 (8*slot true) true
  unfold ctxFillAD
  rw [fillAD_off f3 p3 _ _ off, fillAD_off f2 p2 _ _ off, fillAD_off f1 p1 _ _ off,
    fillAD_off live psc _ _ off]

theorem primeAD_off {b : ByteArray} {t : Tenant} {x : XSt} (h : BootCacheWalk.Ready b t x.m)
    (i : Bool) {a : Nat} (off : OffTables a) : (primeAD i x).m.mem a = x.m.mem a :=
  ctxFillAD_off (m := supM x.m) ⟨h.live.certified, h.live.tables, h.live.activeRoot⟩
    (pscSound_same h.psc (SameMem.refl _) rfl rfl) i off

theorem root_off (i : Bool) : OffTables (token i + 8) := by
  intro u; cases u <;> cases i <;> simp [TableByte, token, Sys.KBootPages.root]

theorem peer_off (i : Bool) : OffTables (token i + 16) := by
  intro u; cases u <;> cases i <;> simp [TableByte, token, Sys.KBootPages.root]

theorem primeAD_root {b : ByteArray} {t : Tenant} {x : XSt} (h : BootCacheWalk.Ready b t x.m)
    (i : Bool) (root : x.m.mem (token i+8) = x.m.cr3) :
    (primeAD i x).m.mem (token i+8) = (primeAD i x).m.cr3 := by
  rw [primeAD_off h i (root_off i), (ServicePilotFetchResidue.primeAD_cold i x).2.1]; exact root

theorem primeAD_peer {b : ByteArray} {t : Tenant} {x : XSt} (h : BootCacheWalk.Ready b t x.m)
    (i : Bool) (peer : x.m.mem (token i+16) = token (!i)) :
    (primeAD i x).m.mem (token i+16) = token (!i) := by
  rw [primeAD_off h i (peer_off i)]; exact peer

/-! ## Delivery factored over any stable, table-only faulting step -/

theorem deliverA_of {t : Tenant} {s s' : XSt} (st : Low.Stable (sup s) (sup s'))
    (keep : ∀ a, ¬ TableByte t a → s'.m.mem a = s.m.mem a)
    (ctx : Context (sup s) false) (root : s.m.mem (token false+8) = s.m.cr3)
    (peer : s.m.mem (token false+16) = token true) (tr : Trap) :
    Saved (install (sup s') false tr) (save (install (sup s') false tr)) false ∧
      (save (install (sup s') false tr)).m.mem current = token false ∧
      ∀ a, ¬ Writable t a → (save (install (sup s') false tr)).m.mem a = s.m.mem a := by
  have ctx1 : Context (sup s') false :=
    ⟨fun w => st.hit (ctx.stackPage w), fun j w => st.hit (ctx.jobs j w),
     fun w => st.hit (ctx.resultPage w)⟩
  have n8 : ¬TableByte t (token false + 8) := root_off false t
  have n16 : ¬TableByte t (token false + 16) := peer_off false t
  have root1 : (sup s').m.mem (token false+8) = (sup s').m.cr3 := by
    change s'.m.mem _ = s'.m.cr3
    rw [keep _ n8]; exact root.trans st.cr3.symm
  have peer1 : (sup s').m.mem (token false+16) = token true := by
    change s'.m.mem _ = _
    rw [keep _ n16]; exact peer
  obtain ⟨inc, -, -⟩ := installed ctx1 root1 peer1 tr
  have saved := save_correct inc
  have mx := install_mem (sup s') tr
  generalize hx : install (sup s') false tr = x at inc saved mx ⊢
  have sp : (cld x).r RSP = frame false + 120 := inc.sp
  have kb : X86.KBASE = 140737488355328 := by decide
  have sk : BootWrapped.stack false = 0x10cf48 := by decide
  have hits (k) (hk : k < regs.length) :
      Low.Hit (cld x).m ((cld x).r RSP - 8*(k+1)) true := by
    rw [sp, frame_val]; change k < 15 at hk
    apply same_page (inc.stackPage true) (by rw [kb]; omega)
    unfold X86.vpn; rw [sk]; omega
  have pr := Low.pushes regs (cld x) (by decide) (by rw [sp, frame_val]; decide) hits
  have rest := pr.2.2.1
  have len : 8 * regs.length = 120 := rfl
  rw [sp, len] at rest
  refine ⟨saved, saved.active, ?_⟩
  intro a na
  simp only [Writable, not_or, not_and, Nat.not_lt] at na
  obtain ⟨nt, nc, nf⟩ := na
  have outside : a < frame false + 120 - 120 ∨ frame false + 120 ≤ a := by
    by_cases h : frame false ≤ a
    · exact Or.inr (by have := nf h; omega)
    · exact Or.inl (by omega)
  have lo : a < frame false ∨ frame false + 176 ≤ a := by
    by_cases h : frame false ≤ a
    · exact Or.inr (nf h)
    · exact Or.inl (by omega)
  unfold save
  rw [rest a outside]
  exact (mx a nc lo).trans (keep a nt)

theorem deliverB_of {s s' : XSt} (st : Low.Stable (sup s) (sup s'))
    (keep : ∀ a, ¬ TableByte .b a → s'.m.mem a = s.m.mem a)
    (ctx : Context (sup s) true) (root : s.m.mem (token true+8) = s.m.cr3)
    (peer : s.m.mem (token true+16) = token false) (tr : Trap) :
    Saved (install (sup s') true tr) (save (install (sup s') true tr)) true ∧
      (save (install (sup s') true tr)).m.mem current = token true ∧
      ∀ a, ¬ WritableB a → (save (install (sup s') true tr)).m.mem a = s.m.mem a := by
  have ctx1 : Context (sup s') true :=
    ⟨fun w => st.hit (ctx.stackPage w), fun j w => st.hit (ctx.jobs j w),
     fun w => st.hit (ctx.resultPage w)⟩
  have n8 : ¬TableByte .b (token true + 8) := root_off true .b
  have n16 : ¬TableByte .b (token true + 16) := peer_off true .b
  have root1 : (sup s').m.mem (token true+8) = (sup s').m.cr3 := by
    change s'.m.mem _ = s'.m.cr3
    rw [keep _ n8]; exact root.trans st.cr3.symm
  have peer1 : (sup s').m.mem (token true+16) = token false := by
    change s'.m.mem _ = _
    rw [keep _ n16]; exact peer
  obtain ⟨inc, -⟩ := ServicePilotDeniedB.installedB ctx1 root1 peer1 tr
  have saved := save_correct inc
  have mx := install_memB (sup s') tr
  generalize hx : install (sup s') true tr = x at inc saved mx ⊢
  have sp : (cld x).r RSP = frame true + 120 := inc.sp
  have kb : X86.KBASE = 140737488355328 := by decide
  have sk : BootWrapped.stack true = 0x116f48 := by decide
  have hits (k) (hk : k < regs.length) :
      Low.Hit (cld x).m ((cld x).r RSP - 8*(k+1)) true := by
    rw [sp, frameB_val]; change k < 15 at hk
    apply same_page (inc.stackPage true) (by rw [kb]; omega)
    unfold X86.vpn; rw [sk]; omega
  have pr := Low.pushes regs (cld x) (by decide) (by rw [sp, frameB_val]; decide) hits
  have rest := pr.2.2.1
  have len : 8 * regs.length = 120 := rfl
  rw [sp, len] at rest
  refine ⟨saved, saved.active, ?_⟩
  intro a na
  simp only [WritableB, not_or, not_and, Nat.not_lt] at na
  obtain ⟨nt, nc, nf⟩ := na
  have outside : a < frame true + 120 - 120 ∨ frame true + 120 ≤ a := by
    by_cases h : frame true ≤ a
    · exact Or.inr (by have := nf h; omega)
    · exact Or.inl (by omega)
  have lo : a < frame true ∨ frame true + 176 ≤ a := by
    by_cases h : frame true ≤ a
    · exact Or.inr (nf h)
    · exact Or.inl (by omega)
  unfold save
  rw [rest a outside]
  exact (mx a nc lo).trans (keep a nt)

/-! ## Denied data access from `primeAD` -/

theorem access_stable {b : ByteArray} {t : Tenant} {s : XSt} (h : BootCacheWalk.Ready b t s.m)
    {op : Insn} {ra : Nat} {wr : Bool} (acc : target op = some (ra, wr))
    (deny : (xlate s.m (s.m.reg ra) wr).1 = none) :
    Low.Stable (sup s) (sup (access s op)) ∧
      ∀ a, ¬ TableByte t a → (access s op).m.mem a = s.m.mem a := by
  obtain ⟨_, tl, c3, _, sm, ac, pk, _, w⟩ := ServicePilotDenied.denied_step h.live h.psc acc deny
  exact ⟨⟨tl, c3, rfl, sm, ac, pk⟩, fun a n => (w a).resolve_right n⟩

/-- Tenant A, A/D-keeping fills: delivery of a denied access. Off `Writable`,
memory equals the primed memory (`SameMem` to `x.m.mem` by `primeAD_same`). -/
theorem delivered_primeADA {b : ByteArray} {t : Tenant} {x : XSt}
    (h : BootCacheWalk.Ready b t x.m) (cold : ∀ k key, x.m.psc (pcid x.m) k key = none)
    {op : Insn} {ra : Nat} {wr : Bool} (acc : target op = some (ra, wr))
    (deny : (xlate (primeAD false x).m (x.m.reg ra) wr).1 = none)
    (root : x.m.mem (token false+8) = x.m.cr3) (peer : x.m.mem (token false+16) = token true)
    (tr : Trap) :
    Saved (install (sup (access (primeAD false x) op)) false tr)
        (deliveredSupA (primeAD false x) op tr) false ∧
      (deliveredSupA (primeAD false x) op tr).m.mem current = token false ∧
      ∀ a, ¬ Writable t a →
        (deliveredSupA (primeAD false x) op tr).m.mem a = (primeAD false x).m.mem a := by
  have r := primeAD_ready h cold false
  obtain ⟨st, keep⟩ := access_stable r acc deny
  unfold deliveredSupA
  exact deliverA_of st keep (primeAD_context h cold false)
    (primeAD_root h false root)
    (primeAD_peer h false peer) tr

theorem prefix_primeADA {b : ByteArray} {t : Tenant} {x : XSt}
    (h : BootCacheWalk.Ready b t x.m) (cold : ∀ k key, x.m.psc (pcid x.m) k key = none)
    {op : Insn} {ra : Nat} {wr : Bool} (acc : target op = some (ra, wr))
    (deny : (xlate (primeAD false x).m (x.m.reg ra) wr).1 = none)
    (root : x.m.mem (token false+8) = x.m.cr3) (peer : x.m.mem (token false+16) = token true)
    (tr : Trap) (log : List Nat)
    (ok : ∀ p ∈ log, ∃ t' k v, Walk b (Sys.KBootPages.root t') k v p) :
    log.map (deliveredSupA (primeAD false x) op tr).m.mem = log.map (primeAD false x).m.mem := by
  apply List.map_congr_left
  intro p hp
  obtain ⟨t', k, v, w⟩ := ok p hp
  exact (delivered_primeADA h cold acc deny root peer tr).2.2 p
    (walk_not_writable h.live.certified t t' w)

/-- Tenant B, A/D-keeping fills. -/
theorem delivered_primeADB {b : ByteArray} {x : XSt}
    (h : BootCacheWalk.Ready b .b x.m) (cold : ∀ k key, x.m.psc (pcid x.m) k key = none)
    {op : Insn} {ra : Nat} {wr : Bool} (acc : target op = some (ra, wr))
    (deny : (xlate (primeAD true x).m (x.m.reg ra) wr).1 = none)
    (root : x.m.mem (token true+8) = x.m.cr3) (peer : x.m.mem (token true+16) = token false)
    (tr : Trap) :
    Saved (install (sup (access (primeAD true x) op)) true tr)
        (deliveredSupB (primeAD true x) op tr) true ∧
      (deliveredSupB (primeAD true x) op tr).m.mem current = token true ∧
      ∀ a, ¬ WritableB a →
        (deliveredSupB (primeAD true x) op tr).m.mem a = (primeAD true x).m.mem a :=
  ServicePilotContextB.delivered_readySup (primeAD_ready h cold true) acc deny
    (primeAD_context h cold true) (primeAD_root h true root)
    (primeAD_peer h true peer) tr

theorem prefix_primeADB {b : ByteArray} {x : XSt}
    (h : BootCacheWalk.Ready b .b x.m) (cold : ∀ k key, x.m.psc (pcid x.m) k key = none)
    {op : Insn} {ra : Nat} {wr : Bool} (acc : target op = some (ra, wr))
    (deny : (xlate (primeAD true x).m (x.m.reg ra) wr).1 = none)
    (root : x.m.mem (token true+8) = x.m.cr3) (peer : x.m.mem (token true+16) = token false)
    (tr : Trap) (log : List Nat)
    (ok : ∀ p ∈ log, ∃ t' k v, Walk b (Sys.KBootPages.root t') k v p) :
    log.map (deliveredSupB (primeAD true x) op tr).m.mem = log.map (primeAD true x).m.mem :=
  ServicePilotContextB.prefix_unchangedSup (primeAD_ready h cold true) acc deny
    (primeAD_context h cold true) (primeAD_root h true root)
    (primeAD_peer h true peer) tr log ok

/-! ## Faulting instruction fetch -/

/-- A faulting fetch keeps the translation context and writes only table bytes. -/
theorem fetch_fault {b : ByteArray} {t : Tenant} {s : MSt} (live : Live b t s) (psc : PscSound s)
    {rip : Nat} (fault : (fetchStep s rip).1 = none) :
    (fetchStep s rip).2.reg = s.reg ∧ (fetchStep s rip).2.tlb = s.tlb ∧
      (fetchStep s rip).2.cr3 = s.cr3 ∧ (fetchStep s rip).2.cpl = s.cpl ∧
      (fetchStep s rip).2.smap = s.smap ∧ (fetchStep s rip).2.ac = s.ac ∧
      (fetchStep s rip).2.pkru = s.pkru ∧
      ∀ a, (fetchStep s rip).2.mem a = s.mem a ∨ TableByte t a := by
  have ww := walkFrom_writes live psc rip
  have key : (xfetch s rip).2.1 = s.tlb ∧ ∀ a, (xfetch s rip).2.2.2 a = s.mem a ∨ TableByte t a := by
    have f : (xfetch s rip).1 = none := by
      unfold fetchStep at fault; split at fault
      · cases fault
      · next h => rw [h]
    by_cases hk : KBASE ≤ rip
    · simp [xfetch, hk]
    cases hl : look s.tlb (pcid s) (vpn rip) with
    | some v => simp [xfetch, hk, hl]
    | none =>
      rw [show xfetch s rip = fmiss s rip by simp [xfetch, hk, hl]] at f ⊢
      unfold fmiss at f ⊢
      generalize walkFrom s rip = r at ww f ⊢
      rcases r with ⟨_ | L, c, m⟩
      · exact ⟨rfl, ww⟩
      · dsimp only at f ⊢
        split
        · next ok => simp [ok] at f
        · exact ⟨rfl, ww⟩
  unfold fetchStep
  generalize xfetch s rip = r at key ⊢
  rcases r with ⟨_ | pa, tl, c, m⟩ <;> exact ⟨rfl, key.1, rfl, rfl, rfl, rfl, rfl, key.2⟩

/-- The faulting fetch as an `XSt` step. -/
def fetchX (s : XSt) (rip : Nat) : XSt := { s with m := (fetchStep s.m rip).2 }

def deliveredFetchA (s : XSt) (rip : Nat) (tr : Trap) : XSt := save (install (sup (fetchX s rip)) false tr)
def deliveredFetchB (s : XSt) (rip : Nat) (tr : Trap) : XSt := save (install (sup (fetchX s rip)) true tr)

theorem fetch_stable {b : ByteArray} {t : Tenant} {s : XSt} (h : BootCacheWalk.Ready b t s.m)
    {rip : Nat} (fault : (fetchStep s.m rip).1 = none) :
    Low.Stable (sup s) (sup (fetchX s rip)) ∧
      ∀ a, ¬ TableByte t a → (fetchX s rip).m.mem a = s.m.mem a := by
  have f := fetch_fault h.live h.psc fault
  exact ⟨⟨f.2.1, f.2.2.1, rfl, f.2.2.2.2.1, f.2.2.2.2.2.1, f.2.2.2.2.2.2.1⟩,
    fun a n => (f.2.2.2.2.2.2.2 a).resolve_right n⟩

theorem delivered_fetchA {b : ByteArray} {t : Tenant} {x : XSt}
    (h : BootCacheWalk.Ready b t x.m) (cold : ∀ k key, x.m.psc (pcid x.m) k key = none)
    {rip : Nat} (fault : (fetchStep (primeAD false x).m rip).1 = none)
    (root : x.m.mem (token false+8) = x.m.cr3) (peer : x.m.mem (token false+16) = token true)
    (tr : Trap) :
    Saved (install (sup (fetchX (primeAD false x) rip)) false tr)
        (deliveredFetchA (primeAD false x) rip tr) false ∧
      (deliveredFetchA (primeAD false x) rip tr).m.mem current = token false ∧
      ∀ a, ¬ Writable t a →
        (deliveredFetchA (primeAD false x) rip tr).m.mem a = (primeAD false x).m.mem a := by
  obtain ⟨st, keep⟩ := fetch_stable (primeAD_ready h cold false) fault
  unfold deliveredFetchA
  exact deliverA_of st keep (primeAD_context h cold false)
    (primeAD_root h false root)
    (primeAD_peer h false peer) tr

theorem delivered_fetchB {b : ByteArray} {x : XSt}
    (h : BootCacheWalk.Ready b .b x.m) (cold : ∀ k key, x.m.psc (pcid x.m) k key = none)
    {rip : Nat} (fault : (fetchStep (primeAD true x).m rip).1 = none)
    (root : x.m.mem (token true+8) = x.m.cr3) (peer : x.m.mem (token true+16) = token false)
    (tr : Trap) :
    Saved (install (sup (fetchX (primeAD true x) rip)) true tr)
        (deliveredFetchB (primeAD true x) rip tr) true ∧
      (deliveredFetchB (primeAD true x) rip tr).m.mem current = token true ∧
      ∀ a, ¬ WritableB a →
        (deliveredFetchB (primeAD true x) rip tr).m.mem a = (primeAD true x).m.mem a := by
  obtain ⟨st, keep⟩ := fetch_stable (primeAD_ready h cold true) fault
  unfold deliveredFetchB
  exact deliverB_of st keep (primeAD_context h cold true)
    (primeAD_root h true root)
    (primeAD_peer h true peer) tr

theorem prefix_fetchA {b : ByteArray} {t : Tenant} {x : XSt}
    (h : BootCacheWalk.Ready b t x.m) (cold : ∀ k key, x.m.psc (pcid x.m) k key = none)
    {rip : Nat} (fault : (fetchStep (primeAD false x).m rip).1 = none)
    (root : x.m.mem (token false+8) = x.m.cr3) (peer : x.m.mem (token false+16) = token true)
    (tr : Trap) (log : List Nat)
    (ok : ∀ p ∈ log, ∃ t' k v, Walk b (Sys.KBootPages.root t') k v p) :
    log.map (deliveredFetchA (primeAD false x) rip tr).m.mem = log.map (primeAD false x).m.mem := by
  apply List.map_congr_left
  intro p hp
  obtain ⟨t', k, v, w⟩ := ok p hp
  exact (delivered_fetchA h cold fault root peer tr).2.2 p
    (walk_not_writable h.live.certified t t' w)

theorem prefix_fetchB {b : ByteArray} {x : XSt}
    (h : BootCacheWalk.Ready b .b x.m) (cold : ∀ k key, x.m.psc (pcid x.m) k key = none)
    {rip : Nat} (fault : (fetchStep (primeAD true x).m rip).1 = none)
    (root : x.m.mem (token true+8) = x.m.cr3) (peer : x.m.mem (token true+16) = token false)
    (tr : Trap) (log : List Nat)
    (ok : ∀ p ∈ log, ∃ t' k v, Walk b (Sys.KBootPages.root t') k v p) :
    log.map (deliveredFetchB (primeAD true x) rip tr).m.mem = log.map (primeAD true x).m.mem := by
  apply List.map_congr_left
  intro p hp
  obtain ⟨t', k, v, w⟩ := ok p hp
  exact (delivered_fetchB h cold fault root peer tr).2.2 p
    (walk_not_writableB h.live.certified t' w)

/-! ## Non-vacuity on the shipped pilot -/

/-- CPL3 fetches from the direct map fault. -/
theorem fetch_kbase (s : MSt) {va : Nat} (hu : s.cpl = 3) (hk : KBASE ≤ va) :
    (fetchStep s va).1 = none := by
  simp [fetchStep, xfetch, hk, hu]

def witAD (i : Bool) : XSt := primeAD i (raw i)

theorem witAD_premises (i : Bool) :
    BootCacheWalk.Ready pilot (ten i) (witAD i).m ∧ Context (sup (witAD i)) i ∧
      ¬ Context (witAD i) i ∧
      (xlate (witAD i).m ((raw i).m.reg 0) false).1 = none ∧
      (fetchStep (witAD i).m KBASE).1 = none ∧
      (raw i).m.mem (token i + 8) = (raw i).m.cr3 ∧
      (raw i).m.mem (token i + 16) = token (!i) := by
  have r : BootCacheWalk.Ready pilot (ten i) (witAD i).m :=
    primeAD_ready (raw_ready i) (raw_cold i) i
  exact ⟨r, primeAD_context (raw_ready i) (raw_cold i) i,
    ServicePilotContextB.no_context r.tlb r.user i,
    ServicePilotDeniedB.faults_kbase _ false r.user (Nat.le_refl _),
    fetch_kbase _ r.user (Nat.le_refl _), raw_root i, raw_peer i⟩

/-- Concrete instance for A: the faulting KBASE load, A/D-keeping fills. -/
theorem witAD_deliveredA (tr : Trap) :
    Saved (install (sup (access (primeAD false (raw false)) (.ld 0 0))) false tr)
        (deliveredSupA (primeAD false (raw false)) (.ld 0 0) tr) false ∧
      (deliveredSupA (primeAD false (raw false)) (.ld 0 0) tr).m.mem current = token false ∧
      ∀ a, ¬ Writable (ten false) a →
        (deliveredSupA (primeAD false (raw false)) (.ld 0 0) tr).m.mem a =
          (primeAD false (raw false)).m.mem a :=
  delivered_primeADA (raw_ready false) (raw_cold false)
    ld_target (witAD_premises false).2.2.2.1 (raw_root false) (raw_peer false) tr

/-- Concrete instance for B. -/
theorem witAD_deliveredB (tr : Trap) :
    Saved (install (sup (access (primeAD true (raw true)) (.ld 0 0))) true tr)
        (deliveredSupB (primeAD true (raw true)) (.ld 0 0) tr) true ∧
      (deliveredSupB (primeAD true (raw true)) (.ld 0 0) tr).m.mem current = token true ∧
      ∀ a, ¬ WritableB a →
        (deliveredSupB (primeAD true (raw true)) (.ld 0 0) tr).m.mem a =
          (primeAD true (raw true)).m.mem a :=
  delivered_primeADB (raw_ready true) (raw_cold true)
    ld_target (witAD_premises true).2.2.2.1 (raw_root true) (raw_peer true) tr

/-- Concrete instance for A: the faulting fetch at KBASE. -/
theorem witAD_fetchA (tr : Trap) :
    Saved (install (sup (fetchX (primeAD false (raw false)) KBASE)) false tr)
        (deliveredFetchA (primeAD false (raw false)) KBASE tr) false ∧
      (deliveredFetchA (primeAD false (raw false)) KBASE tr).m.mem current = token false ∧
      ∀ a, ¬ Writable (ten false) a →
        (deliveredFetchA (primeAD false (raw false)) KBASE tr).m.mem a =
          (primeAD false (raw false)).m.mem a :=
  delivered_fetchA (raw_ready false) (raw_cold false)
    (witAD_premises false).2.2.2.2.1 (raw_root false) (raw_peer false) tr

/-- Concrete instance for B: the faulting fetch at KBASE. -/
theorem witAD_fetchB (tr : Trap) :
    Saved (install (sup (fetchX (primeAD true (raw true)) KBASE)) true tr)
        (deliveredFetchB (primeAD true (raw true)) KBASE tr) true ∧
      (deliveredFetchB (primeAD true (raw true)) KBASE tr).m.mem current = token true ∧
      ∀ a, ¬ WritableB a →
        (deliveredFetchB (primeAD true (raw true)) KBASE tr).m.mem a =
          (primeAD true (raw true)).m.mem a :=
  delivered_fetchB (raw_ready true) (raw_cold true)
    (witAD_premises true).2.2.2.2.1 (raw_root true) (raw_peer true) tr

end FormLang.Architecture.ServicePilotDeliveredAD
