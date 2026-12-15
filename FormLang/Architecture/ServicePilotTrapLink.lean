import FormLang.Architecture.ServicePilotIretTrace

/-! The trap memory of `entryB_load_iret` derived from the guest run.

`ServicePilotIretTrace.iret_trace_witness` met `adR` with a hand-chosen raw trap
memory (`trapMem`, `M0` on table pages). Here the raw memory is computed from
the guest's final view memory `V = (runG G (postIret k)).mem`:

* `unview V R`: on a table page (`Masked`) at an 8-aligned raw address
  `p*4096 + 8*i`, the guest's view word `V (p*4096 + i)` (so the walks' A/D
  updates are carried back into raw byte layout); on unaligned table-page bytes,
  which no view word covers, the pre-run raw memory `R`; elsewhere `V`.
  `view_unview`: viewing `unview V R` gives back `V` on every table word.
* `trapRaw V R`: `unview V R` with the trap delivery's `token false` at
  `current` (0x101128).
* `ready_run`: `Ready` holds after every `UserTrace` run, so `V` satisfies
  `Tables pilot` (walks only change A/D bits).
* `derived_dw`, `derived_adR`: for every `Le` of early sources, every `k` with
  `k.mem = view M0`, and every `UserTrace` run `G`, the premises `dw` and `adR`
  hold for `Mt = trapRaw V M0`; `derived_pre` gives `Pre` for the trap-stub state.
* `entryB_load_run`: `entryB_load_iret` with `Mt` derived from the run, no `Mt`
  argument; the example below instantiates it with the nonempty `callTrace`.
* `call_store_xlate`, `call_load_xlate`: on the real pilot state `k0 ram`, the
  `st` of `callTrace` translates through a cold walk of A's tables to
  0x108ff8 (A's private stack page `(259+5)*4096`), and the following `ld`
  hits the filled TLB entry and translates to the same address. `call_readback`
  proves that the load returns the stored word, not just that the address agrees.

Gaps: unaligned table-page bytes take the pre-run raw value (the view model
has no word for them); the guest trace is still the `callTrace` abstraction of
the CALL; the trap delivery itself is modeled only by its `current` write.
The dispatch proof explicitly executes `yieldTail` without checking the actual
branch. In particular it is not evidence for a B dispatch on INT 129. -/
namespace FormLang.Architecture.ServicePilotTrapLink
open Backend.X64 Backend.X64.Dispatch.Low X86
open X86.Ni (Same)
open BootByteWalk (Bytes word)
open ServicePilotWitnessElf (pilot)
open ServicePilotLoadedRun (load)
open ServicePilotCallerReady (runPre setup FlagsOnly)
open ServicePilotEarlyPath (Pre runOps path)
open ServicePilotFrameBLoad (Guard)
open ServicePilotKeptBoot (runG)
open ServicePilotKeptMasked (Masked KeptMasked)
open ServicePilotIretReady (postIret view)
open ServicePilotEntryBWitness (Le0 M0 k0 stub tlbState tlb_hits pre_of le0_src)
open ServicePilotIretTrace (callTrace callTrace_user)
open Sys.KBootPages (jobCR3 Tenant)

instance : DecidablePred Masked := fun a => by unfold Masked; infer_instance

/-- Raw memory from a view memory `V`: table words mapped back to their raw
8-byte slots, pre-run raw `R` on the other table-page bytes, `V` elsewhere. -/
def unview (V R : Nat → Nat) (a : Nat) : Nat :=
  if Masked a then (if a % 8 = 0 then V (a / 4096 * 4096 + a % 4096 / 8) else R a) else V a

/-- `unview`, plus the delivery's `token false` at `current`. -/
def trapRaw (V R : Nat → Nat) (a : Nat) : Nat :=
  if a = 0x101128 then BootPair.token false else unview V R a

/-- Viewing the un-viewed memory returns `V` on every table word. -/
theorem view_unview (V R : Nat → Nat) {a : Nat} (m : Masked a) (lo : a % 4096 < 512) :
    view (unview V R) a = V a := by
  have m' : Masked (a / 4096 * 4096 + 8 * (a % 4096)) := by unfold Masked at *; omega
  simp only [ServicePilotIretReady.view, m, ite_true, BootCacheWalk.tableWordView, unview, m']
  have h8 : (a / 4096 * 4096 + 8 * (a % 4096)) % 8 = 0 := by omega
  simp only [h8, ite_true]
  congr 1; omega

/-- `Ready` along a `UserTrace` run. -/
theorem ready_run {b : ByteArray} {t : Tenant} :
    ∀ (L : List Insn) (s : MSt), BootCacheWalk.Ready b t s →
      ServicePilotEarlyStores.UserTrace L s → BootCacheWalk.Ready b t (runG L s)
  | [], _, r, _ => r
  | op :: L, _, r, ⟨u, ok⟩ => ready_run L _ (ServicePilotEarlyStores.ready_step r op u) ok

/-- A table-page raw address decodes to a tenant, level and cell. -/
theorem cell_of {a : Nat} (m : Masked a) :
    ∃ t l, l < 4 ∧ a / 4096 = Sys.KBootPages.root t + l := by
  unfold Masked at m
  by_cases h : a < 0x107000
  · exact ⟨.a, a / 4096 - 259, by omega, by simp only [Sys.KBootPages.root]; omega⟩
  · exact ⟨.b, a / 4096 - 269, by omega, by simp only [Sys.KBootPages.root]; omega⟩

/-- Same-ness of an un-viewed table cell with the raw base, from `Tables` on the
view and `ByteTables` on the raw base. -/
theorem unview_same {V R : Nat → Nat} (tv : BootCacheLive.Tables pilot V)
    (bt : ServicePilotTableBridge.ByteTables pilot R) {a : Nat} (m : Masked a) :
    Same (unview V R a) (R a) := by
  unfold unview
  simp only [m, ite_true]
  split
  · next h8 =>
    obtain ⟨t, l, hl, e⟩ := cell_of m
    have hi : a % 4096 / 8 < 512 := by omega
    have h1 := tv t l hl _ hi
    have h2 := bt t l hl _ hi
    have hv : (Sys.KBootPages.root t + l) * 4096 + a % 4096 / 8 = a / 4096 * 4096 + a % 4096 / 8 := by
      rw [e]
    have ha : (Sys.KBootPages.root t + l) * 4096 + 8 * (a % 4096 / 8) = a := by
      omega
    rw [hv] at h1; rw [ha] at h2
    exact h1.trans h2.symm
  · exact Same.refl _

section
variable {ram : Bytes} (Le : List (Nat × Nat))
  (hLe : ∀ q ∈ Le, ServicePilotEarlyStores.EarlySrc q.1) (k : MSt)
  (hk : k.mem = view (Le.foldl (fun m q => X86.upd m q.1 q.2) (word (load pilot ram))))
  (g : BootCache.NoGlobalUser k) (sel : k.reg 0 = jobCR3 pilot .a)
  (G : List Insn) (gu : ServicePilotEarlyStores.UserTrace G (postIret k))

/-- The trap memory derived from the run. -/
abbrev runMt : Nat → Nat :=
  trapRaw (runG G (postIret k)).mem (Le.foldl (fun m q => X86.upd m q.1 q.2) (word (load pilot ram)))

include hLe hk g sel gu in
theorem final_ready : BootCacheWalk.Ready pilot .a (runG G (postIret k)) := by
  have e1 : KeptMasked (Le.foldl (fun m q => X86.upd m q.1 q.2) (word (load pilot ram))) ram :=
    ServicePilotKeptMasked.early_masked _ Le
      (fun q hq => ServicePilotEarlyStores.early_src_key (hLe q hq))
  have r0 := (ServicePilotIretReady.ready_postIret e1 k hk g sel 0 (Or.inl (by decide))).1
  exact ready_run G _ r0 gu

theorem derived_dw :
    ∀ a, ¬ Masked a → ¬ ServicePilotDenied.Writable .a a →
      runMt (ram := ram) Le k G a = (runG G (postIret k)).mem a := by
  intro a n w
  have hc : a ≠ 0x101128 := fun e => w (Or.inr (Or.inl e))
  simp only [runMt, trapRaw, unview, hc, n, ite_false]

include hLe hk g sel gu in
theorem derived_adR :
    ∀ a, Guard a → Masked a →
      Same (runMt (ram := ram) Le k G a)
        (Le.foldl (fun m q => X86.upd m q.1 q.2) (word (load pilot ram)) a) := by
  intro a _ m
  have hc : a ≠ 0x101128 := by rintro rfl; unfold Masked at m; omega
  have e1 : KeptMasked (Le.foldl (fun m q => X86.upd m q.1 q.2) (word (load pilot ram))) ram :=
    ServicePilotKeptMasked.early_masked _ Le
      (fun q hq => ServicePilotEarlyStores.early_src_key (hLe q hq))
  have bt := (ServicePilotKeptMasked.loadedBM_of_kept e1).1.1
  have tv := (final_ready Le hLe k hk g sel G gu).live.tables
  simp only [runMt, trapRaw, hc, ite_false]
  exact unview_same tv bt m

/-- The trap-stub state over the derived memory. -/
def stD (ram : Bytes) (gt : BootGate.Gate) (Mt : Nat → Nat) : XSt :=
  { m := { tlbState ram with mem := stub gt Mt, reg := fun _ => 0x10cfc8 } }

theorem derived_pre (gt : BootGate.Gate) : Pre (stD ram gt (runMt (ram := ram) Le k G)) := by
  apply pre_of (tlb_hits ram).1 (tlb_hits ram).2
  simp only [stub, List.foldl, X86.upd]
  rfl

include hLe hk g sel gu in
/-- `entryB_load_iret` composed with the actual guest run: the trap memory is
derived from `runG G (postIret k)`, not chosen. -/
theorem entryB_load_run (gt : BootGate.Gate) :
    let s := stD ram gt (runMt (ram := ram) Le k G)
    let zf := runPre setup (runOps path s)
    let x0 := runPre ServicePilotCallerReady.yieldTail zf
    let si := BootCallSite.issue ServicePilotPublishB.pilotSite x0
    ∃ z, XSteps Dispatch.program 0 si 24 z (7 + Dispatch.ticks (si.m.mem (8*si.r 6)) + 6) ∧
      let y := exec1 .ret z
      let raw := y.m.mem
      let kb := ServicePilotReadyDerive.supervisor pilot raw .b
      BootCallSite.nextPC ServicePilotPublishB.pilotSite y = 0x100337 ∧
      ∃ s0 st u, ServicePilotTenantB.pathT pilot ((BootCallSite.reload ServicePilotPublishB.pilotSite y).r 0) raw kb = some (s0, u) ∧
        ServicePilotTenantB.restorePathB pilot raw kb = some (st, u) ∧
        BootCacheWalk.Ready pilot .b st ∧ st.cr3 = jobCR3 pilot .b ∧ st.cpl = 3 ∧
        u = ⟨0x200000, 0x23, 0x202, 0x205000, 0x1b⟩ ∧
        (∀ g ∈ BootInterrupt.regs, st.reg g = ServicePilotOnlyBRestore.saved raw (ServicePilotOnlyBRestore.slotOf g)) ∧
        ServicePilotIretFields.iretCheck ServicePilotIretFields.gdt ServicePilotIretFields.gdtLimit 0
          ⟨u.rip, u.cs, u.rflags, u.rsp, u.ss⟩ = true :=
  ServicePilotIretReady.entryB_load_iret (ram := ram) Le hLe k hk g sel G gu _ gt
    (derived_dw Le k G) (derived_adR Le hLe k hk g sel G gu) rfl
    (derived_pre (ram := ram) Le k G gt) ⟨rfl, rfl⟩
end

/-- The composition with the nonempty `callTrace` on the pilot state `k0 ram`. -/
example (ram : Bytes) (gt : BootGate.Gate) :=
  entryB_load_run (ram := ram) Le0 le0_src (k0 ram) rfl (by intro v e h; simp [k0] at h) rfl
    callTrace (callTrace_user _) gt

/-! ## `callTrace` translates on the real pilot tables -/

section xl
open X86.Ni (same_present same_nb same_w same_u same_ps same_pk same_setA)
open BootCacheLive (Tables tables_preserved sameMem_upd)

theorem entry_same' {b : ByteArray} (cert : Sys.KBootPages.check b = true) {m : Nat → Nat}
    (tables : Tables b m) (t : Tenant) (l : Nat) (hl : l < 4) (i : Nat) (hi : i < 512) :
    Same (m ((Sys.KBootPages.root t + l) * 4096 + i)) (Sys.KBootPages.expected t l i) := by
  have h := tables t l hl i hi
  rwa [Sys.KBootPages.checked cert t l hl i hi] at h

theorem tables_upd' {b : ByteArray} {m : Nat → Nat} (tables : Tables b m) (a : Nat) :
    Tables b (upd m a (setA (m a))) :=
  tables_preserved tables (sameMem_upd _ _ _ (same_setA _))

/-- The hardware walk from `root t` of a user address in the private stack slot
(PT index 4): leaf frame `(root t + 5) * 4096`, user, writable, key 0, not global. -/
theorem walk_stack {b : ByteArray} (cert : Sys.KBootPages.check b = true) {m : Nat → Nat}
    (tables : Tables b m) (t : Tenant) (v : Nat)
    (i3 : idx v 3 = 0) (i2 : idx v 2 = 0) (i1 : idx v 1 = 1) (i0 : idx v 0 = 4) :
    ∃ L, (walkL v 3 (Sys.KBootPages.root t * 4096) true true false m).1 = some L ∧
      L.frame = (Sys.KBootPages.root t + 5) * 4096 ∧ L.u = true ∧ L.w = true ∧
      L.pk = 0 ∧ L.g = false := by
  have s3 := entry_same' cert tables t 0 (by decide) 0 (by decide)
  simp only [Nat.add_zero] at s3
  have p3 : present (m (Sys.KBootPages.root t * 4096)) = true := by
    rw [same_present s3]; cases t <;> rfl
  have nb3 : nextBase (m (Sys.KBootPages.root t * 4096)) = (Sys.KBootPages.root t + 1) * 4096 := by
    rw [same_nb s3]; cases t <;> rfl
  have w3 : wBit (m (Sys.KBootPages.root t * 4096)) = true := by
    rw [same_w s3]; cases t <;> rfl
  have u3 : uBit (m (Sys.KBootPages.root t * 4096)) = true := by
    rw [same_u s3]; cases t <;> rfl
  generalize hm1 : upd m (Sys.KBootPages.root t * 4096)
    (setA (m (Sys.KBootPages.root t * 4096))) = m1
  have t1 : Tables b m1 := by rw [← hm1]; exact tables_upd' tables _
  have s2 := entry_same' cert t1 t 1 (by decide) 0 (by decide)
  simp only [Nat.add_zero] at s2
  have p2 : present (m1 ((Sys.KBootPages.root t + 1) * 4096)) = true := by
    rw [same_present s2]; cases t <;> rfl
  have nb2 : nextBase (m1 ((Sys.KBootPages.root t + 1) * 4096)) =
      (Sys.KBootPages.root t + 2) * 4096 := by
    rw [same_nb s2]; cases t <;> rfl
  have ps2 : psBit (m1 ((Sys.KBootPages.root t + 1) * 4096)) = false := by
    rw [same_ps s2]; cases t <;> rfl
  have w2 : wBit (m1 ((Sys.KBootPages.root t + 1) * 4096)) = true := by
    rw [same_w s2]; cases t <;> rfl
  have u2 : uBit (m1 ((Sys.KBootPages.root t + 1) * 4096)) = true := by
    rw [same_u s2]; cases t <;> rfl
  generalize hm2 : upd m1 ((Sys.KBootPages.root t + 1) * 4096)
    (setA (m1 ((Sys.KBootPages.root t + 1) * 4096))) = m2
  have t2 : Tables b m2 := by rw [← hm2]; exact tables_upd' t1 _
  have s1 := entry_same' cert t2 t 2 (by decide) 1 (by decide)
  have p1 : present (m2 ((Sys.KBootPages.root t + 2) * 4096 + 1)) = true := by
    rw [same_present s1]; cases t <;> rfl
  have nb1 : nextBase (m2 ((Sys.KBootPages.root t + 2) * 4096 + 1)) =
      (Sys.KBootPages.root t + 3) * 4096 := by
    rw [same_nb s1]; cases t <;> rfl
  have ps1 : psBit (m2 ((Sys.KBootPages.root t + 2) * 4096 + 1)) = false := by
    rw [same_ps s1]; cases t <;> rfl
  have w1 : wBit (m2 ((Sys.KBootPages.root t + 2) * 4096 + 1)) = true := by
    rw [same_w s1]; cases t <;> rfl
  have u1 : uBit (m2 ((Sys.KBootPages.root t + 2) * 4096 + 1)) = true := by
    rw [same_u s1]; cases t <;> rfl
  generalize hm3 : upd m2 ((Sys.KBootPages.root t + 2) * 4096 + 1)
    (setA (m2 ((Sys.KBootPages.root t + 2) * 4096 + 1))) = m3
  have t3 : Tables b m3 := by rw [← hm3]; exact tables_upd' t2 _
  have s0 := entry_same' cert t3 t 3 (by decide) 4 (by decide)
  have p0 : present (m3 ((Sys.KBootPages.root t + 3) * 4096 + 4)) = true := by
    rw [same_present s0]; cases t <;> rfl
  have nb0 : nextBase (m3 ((Sys.KBootPages.root t + 3) * 4096 + 4)) =
      (Sys.KBootPages.root t + 5) * 4096 := by
    rw [same_nb s0]; cases t <;> rfl
  have w0 : wBit (m3 ((Sys.KBootPages.root t + 3) * 4096 + 4)) = true := by
    rw [same_w s0]; cases t <;> rfl
  have u0 : uBit (m3 ((Sys.KBootPages.root t + 3) * 4096 + 4)) = true := by
    rw [same_u s0]; cases t <;> rfl
  have k0' : pkOf (m3 ((Sys.KBootPages.root t + 3) * 4096 + 4)) = 0 := by
    rw [same_pk s0]; cases t <;> rfl
  have g0 : gBit (m3 ((Sys.KBootPages.root t + 3) * 4096 + 4)) = false := by
    have h := s0.1
    simp only [gBit, show ∀ e, e / 256 = e / 128 / 2 from fun e => by omega, h]
    cases t <;> rfl
  rw [walkL]
  simp only [i3, Nat.add_zero, p3, ite_true]
  simp only [show ¬ ((3 = 1 ∨ 3 = 2) ∧ psBit (m (Sys.KBootPages.root t * 4096)) = true) by
    omega, ite_false, nb3, hm1]
  rw [walkL]
  simp only [i2, Nat.add_zero, p2, ite_true, ps2, Bool.false_eq_true, and_false,
    ite_false, nb2, hm2]
  rw [walkL]
  simp only [i1, p1, ite_true, ps1, Bool.false_eq_true, and_false, ite_false, nb1, hm3]
  rw [walkL]
  simp only [i0, p0, ite_true]
  exact ⟨_, rfl, nb0, by simp [u3, u2, u1, u0], by simp [w3, w2, w1, w0], k0', g0⟩

/-- The `callTrace` state at its `st`: after the two `mov`s from `postIret (k0 ram)`. -/
def atStore (ram : Bytes) : MSt :=
  (step (.mov 5 0x200005) (step (.mov 4 0x204ff8) (postIret (k0 ram))).1).1

/-- The `callTrace` state at its `ld`. -/
def atLoad (ram : Bytes) : MSt := (step (.st 4 5) (atStore ram)).1

theorem jobA : jobCR3 pilot .a = 259 * 4096 := by
  have c := ServicePilotIretReady.pilot_accept
  simp only [Sys.KBootPages.accept, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at c
  exact c.2 .a (by simp)

theorem atStore_facts (ram : Bytes) :
    (atStore ram).mem = view (M0 ram) ∧ (atStore ram).cr3 = 259 * 4096 ∧
    (atStore ram).tlb = (fun _ _ => none) ∧ (atStore ram).psc = (fun _ _ _ => none) ∧
    (atStore ram).cpl = 3 ∧ (atStore ram).pkru = 0 ∧ (atStore ram).reg 4 = 0x204ff8 := by
  simp only [atStore, postIret, ServicePilotReadyDerive.entered, k0, step, jobA]
  refine ⟨trivial, by decide, ?_, ?_, trivial, trivial, by simp [upd]⟩
  · funext q v; simp [invPcid]
  · funext q k key; simp [pscInv]

theorem atStore_tables (ram : Bytes) : Tables pilot (atStore ram).mem := by
  rw [(atStore_facts ram).1]
  exact ServicePilotIretReady.view_tables
    (ServicePilotKeptMasked.early_masked _ Le0
      (fun q hq => ServicePilotEarlyStores.early_src_key (le0_src q hq)))

theorem va_idx : idx 0x204ff8 3 = 0 ∧ idx 0x204ff8 2 = 0 ∧ idx 0x204ff8 1 = 1 ∧
    idx 0x204ff8 0 = 4 := by decide

private theorem cold_stack {b : ByteArray} (cert : Sys.KBootPages.check b = true)
    (s : MSt) (tables : Tables b s.mem) (hc : s.cr3 = 259 * 4096)
    (ht : s.tlb = fun _ _ => none) (hp : s.psc = fun _ _ _ => none)
    (hu : s.cpl = 3) (hk : s.pkru = 0) :
    ∃ L : Leaf, L.frame = 264 * 4096 ∧ L.u = true ∧ L.g = false ∧
      (xlate s 0x204ff8 true).1 = some 0x108ff8 ∧
      (xlate s 0x204ff8 true).2.1 =
        fun q v => if q = 0 ∧ v = vpn 0x204ff8 then some (X86.enc L true) else none := by
  obtain ⟨i3, i2, i1, i0⟩ := va_idx
  obtain ⟨L, hw, hf, hlu, hlw, hlk, hlg⟩ :=
    walk_stack cert tables .a 0x204ff8 i3 i2 i1 i0
  refine ⟨L, hf, hlu, hlg, ?_⟩
  have kb : ¬ KBASE ≤ 0x204ff8 := by unfold KBASE; decide
  have hr : root s = Sys.KBootPages.root .a * 4096 := by
    simp only [root, hc]; rfl
  have hq : pcid s = 0 := by simp only [pcid, hc]
  have cold : hitOk s 0x204ff8 true = false := by simp [hitOk, look, ht]
  have walk : (walkFrom s 0x204ff8).1 = some L := by
    simp only [walkFrom, X86.start, hp, hr]; exact hw
  have permit : allowed s true L.w L.u L.pk = true := by
    simp [allowed, hlw, hlu, hlk, hu, hk]
  simp only [xlate, kb, cold, Bool.false_eq_true, ite_false, xmiss, walk, permit, ite_true,
    hlg, hq, ht, Bool.true_or, hf]
  constructor <;> trivial

/-- The `st` of `callTrace` translates (cold walk of A's tables) to 0x108ff8,
and its TLB fill is a dirty user entry for `vpn 0x204ff8` under PCID 0. -/
theorem call_store_xlate (ram : Bytes) :
    ∃ L : Leaf, L.frame = 264 * 4096 ∧ L.u = true ∧ L.g = false ∧
      (xlate (atStore ram) 0x204ff8 true).1 = some 0x108ff8 ∧
      (xlate (atStore ram) 0x204ff8 true).2.1 =
        fun q v => if q = 0 ∧ v = vpn 0x204ff8 then some (enc L true) else none := by
  obtain ⟨-, hc, ht, hp, hu, hk, -⟩ := atStore_facts ram
  apply cold_stack _ _ (atStore_tables ram) hc ht hp hu hk
  have c := ServicePilotIretReady.pilot_accept
  simp only [Sys.KBootPages.accept, Bool.and_eq_true] at c
  exact c.1

/-- Project a successful store without unfolding the particular machine image. -/
private theorem stored {s : MSt} {v p : Nat} (addr : s.reg 4 = v)
    (ok : (xlate s v true).1 = some p) :
    (step (.st 4 5) s).1 = { s with
      mem := upd (xlate s v true).2.2.2 p (s.reg 5), tlb := (xlate s v true).2.1,
      psc := fillPsc s v, dc := dcAcc s v p } := by
  simp only [step, addr]
  generalize xlate s v true = r at ok ⊢
  rcases r with ⟨_ | q, t, w, m⟩
  · cases ok
  · cases Option.some.inj ok; rfl

private theorem stack_hit {s : MSt} {L : Leaf}
    (hc : s.cr3 = 259 * 4096) (hu : s.cpl = 3) (hk : s.pkru = 0)
    (hf : L.frame = 264 * 4096) (hlu : L.u = true)
    (ht : s.tlb = fun q v => if q = 0 ∧ v = vpn 0x204ff8 then some (X86.enc L true) else none) :
    hitOk s 0x204ff8 false = true ∧ (xlate s 0x204ff8 false).1 = some 0x108ff8 := by
  have kb : ¬ KBASE ≤ 0x204ff8 := by unfold KBASE; decide
  have hq : pcid s = 0 := by simp only [pcid, hc]
  have hl : look s.tlb 0 (vpn 0x204ff8) = some (X86.enc L true) := by simp [ht, look]
  have hit : hitOk s 0x204ff8 false = true := by simp [hitOk, hq, hl]
  have ub : uBit (X86.enc L true) = true := by
    simp only [uBit, X86.enc, hlu, hf, ite_true, decide_eq_true_eq]
    split <;> split <;> omega
  have fb : fr (X86.enc L true) = 264 * 4096 := by
    exact (X86.Ni.fr_enc L true (by rw [hf]) (by rw [hf]; decide)).trans hf
  refine ⟨hit, ?_⟩
  simp [xlate, kb, hit, hq, hl, allowed, hu, hk, ub, fb]

private theorem after_store {s : MSt} {L : Leaf}
    (hc : s.cr3 = 259 * 4096) (hu : s.cpl = 3) (hk : s.pkru = 0) (r4 : s.reg 4 = 0x204ff8)
    (hf : L.frame = 264 * 4096) (hlu : L.u = true)
    (hx : (xlate s 0x204ff8 true).1 = some 0x108ff8)
    (ht : (xlate s 0x204ff8 true).2.1 = fun q v =>
      if q = 0 ∧ v = vpn 0x204ff8 then some (X86.enc L true) else none) :
    let z := (step (.st 4 5) s).1
    z.reg 4 = 0x204ff8 ∧ hitOk z 0x204ff8 false = true ∧
      (xlate z 0x204ff8 false).1 = some 0x108ff8 := by
  dsimp only
  refine ⟨?_, stack_hit (s := (step (.st 4 5) s).1) ?_ ?_ ?_ hf hlu ?_⟩ <;>
    simp only [stored r4 hx]
  · exact r4
  · exact hc
  · exact hu
  · exact hk
  · exact ht

private theorem stack_hit_of_store (s : MSt) (hc : s.cr3 = 259 * 4096) (hu : s.cpl = 3)
    (hk : s.pkru = 0) (hr4 : s.reg 4 = 0x204ff8)
    (store : ∃ L : Leaf, L.frame = 264 * 4096 ∧ L.u = true ∧ L.g = false ∧
      (xlate s 0x204ff8 true).1 = some 0x108ff8 ∧ (xlate s 0x204ff8 true).2.1 =
        fun q v => if q = 0 ∧ v = vpn 0x204ff8 then some (X86.enc L true) else none) :
    let z := (step (.st 4 5) s).1
    z.reg 4 = 0x204ff8 ∧ hitOk z 0x204ff8 false = true ∧
      (xlate z 0x204ff8 false).1 = some 0x108ff8 := by
  obtain ⟨L, hf, hlu, _, hx, htl⟩ := store
  exact after_store (s := s) (L := L) hc hu hk hr4 hf hlu hx htl

/-- The `ld` of `callTrace` hits the TLB entry the `st` filled and translates to
the same physical address 0x108ff8. -/
theorem call_load_xlate (ram : Bytes) :
    let z := (step (.st 4 5) (atStore ram)).1
    z.reg 4 = 0x204ff8 ∧ hitOk z 0x204ff8 false = true ∧
      (xlate z 0x204ff8 false).1 = some 0x108ff8 := by
  have a := atStore_facts ram
  exact stack_hit_of_store (atStore ram) a.2.1 a.2.2.2.2.1 a.2.2.2.2.2.1 a.2.2.2.2.2.2
    (call_store_xlate ram)

private theorem loaded {s : MSt} {v p : Nat} (addr : s.reg 4 = v)
    (ok : (xlate s v false).1 = some p) (hit : hitOk s v false = true) (low : v < KBASE) :
    (step (.ld 6 4) s).1.reg 6 = s.mem p := by
  have mem : (xlate s v false).2.2.2 = s.mem := by simp [xlate, Nat.not_le_of_gt low, hit]
  simp only [step, addr]
  generalize xlate s v false = r at ok mem ⊢
  rcases r with ⟨_ | q, t, w, m⟩
  · cases ok
  · cases Option.some.inj ok
    change m = s.mem at mem
    simp [mem, upd]

private theorem readback {s : MSt} (r4 : s.reg 4 = 0x204ff8)
    (hx : (xlate s 0x204ff8 true).1 = some 0x108ff8) (t : MSt)
    (e : t = (step (.st 4 5) s).1) (addr : t.reg 4 = 0x204ff8)
    (hit : hitOk t 0x204ff8 false = true) (ok : (xlate t 0x204ff8 false).1 = some 0x108ff8) :
    (step (.ld 6 4) t).1.reg 6 = s.reg 5 := by
  rw [loaded addr ok hit (by unfold KBASE; decide)]
  simp only [e, stored r4 hx, upd, ite_true]

private theorem atStore_return (ram : Bytes) : (atStore ram).reg 5 = 0x200005 := by
  simp only [atStore, step, upd, ite_true]

private theorem trace_readback (g s : MSt)
    (init : (step (.mov 5 0x200005) (step (.mov 4 0x204ff8) g).1).1 = s)
    (r4 : s.reg 4 = 0x204ff8) (r5 : s.reg 5 = 0x200005)
    (hx : (xlate s 0x204ff8 true).1 = some 0x108ff8)
    (access : let z := (step (.st 4 5) s).1
              z.reg 4 = 0x204ff8 ∧ hitOk z 0x204ff8 false = true ∧
                (xlate z 0x204ff8 false).1 = some 0x108ff8) :
    (runG callTrace g).reg 6 = 0x200005 := by
  simp only [runG, callTrace, init]
  exact (readback r4 hx (step (.st 4 5) s).1 rfl access.1 access.2.1 access.2.2).trans r5

theorem call_readback (ram : Bytes) :
    (runG callTrace (postIret (k0 ram))).reg 6 = 0x200005 := by
  have hx : (xlate (atStore ram) 0x204ff8 true).1 = some 0x108ff8 :=
    (call_store_xlate ram).elim (fun _ h => h.2.2.2.1)
  exact trace_readback _ (atStore ram) rfl (atStore_facts ram).2.2.2.2.2.2
    (atStore_return ram) hx (call_load_xlate ram)

end xl

#print axioms walk_stack
#print axioms call_store_xlate
#print axioms call_load_xlate
#print axioms call_readback
#print axioms view_unview
#print axioms derived_adR
#print axioms entryB_load_run

end FormLang.Architecture.ServicePilotTrapLink
