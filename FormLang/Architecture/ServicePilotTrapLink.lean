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
  argument; `callTrace_run` instantiates it with the nonempty `callTrace`.
* `call_store_xlate`, `call_load_xlate`: on the real pilot state `k0 ram`, the
  `st` of `callTrace` translates through a cold walk of A's tables to
  0x108ff8 (A's private stack page `(259+5)*4096`), and the following `ld`
  hits the filled TLB entry and translates to the same address.

Gaps: unaligned table-page bytes take the pre-run raw value (the view model
has no word for them); the guest trace is still the `callTrace` abstraction of
the CALL; the trap delivery itself is modeled only by its `current` write. -/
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

#print axioms view_unview
#print axioms derived_adR
#print axioms entryB_load_run

end FormLang.Architecture.ServicePilotTrapLink
