import FormLang.Architecture.ServicePilotEarlyStores
import FormLang.Architecture.ServicePilotGdtStable

/-! The IRET into tenant A as an `XSt`→`MSt` bridge, and a repaired
`ServicePilotEarlyStores.entryB_load_src`.

Finding. `entryB_load_src` assumed `Ready pilot .a g0` together with
`g0.mem = early stores over word (load pilot ram)`. These are contradictory:
`raw_not_ready`. `Ready` (`BootCacheLive.Tables`) reads A's table entry `i` at
the *word-index* address `(root+l)*4096 + i` (the `MSt` walker's convention,
`BootCacheWalk.tableWordView`), while the raw loaded memory holds the entry
bytes at `+8*i`. At `259*4096+1` the raw word is `4160` and the table entry is
`0`, not `Same`. So the old composition was vacuous.

Bridge. The guest `MSt` memory is the *view* of the raw memory `M`:
`view M a = tableWordView M a` on table pages (`Masked`), `M a` elsewhere.
`postIret k := ServicePilotReadyDerive.entered k 0`: the supervisor's
`movCr3 r0` (modeled) then the IRET (unmodeled in `X86.step`, represented by
`cpl := 3`, all else unchanged). `ready_postIret`: from
* `KeptMasked M ram` (byte tables of the loaded pilot, up to A/D),
* `k.mem = view M`,
* `k.reg 0 = jobCR3 pilot .a` (the CR3 source register),
* TLB/PCID assumption: `BootCache.NoGlobalUser k` only (no global user entry
  in the TLB before the CR3 load; non-global entries of every PCID are allowed,
  since the CR3 write with bit 63 clear flushes the target PCID: `BootCache.flush`),
* a canonical IRET `rip`,
derive `Ready pilot .a (postIret k)`, `cr3 = jobCR3 pilot .a`, and that the
model's `cpl = 3` is the IRET outcome CPL of the pilot frame
(`iretCheck` passes on the image GDT, outcome (CPL3, IF1, IOPL0),
`ServicePilotIretFields.iret_pilot`). `ready_postIret_mem` does the same for any
in-memory GDT satisfying `ServicePilotGdtStable.ImageGdt`.

`entryB_load_iret`: `entryB_load_src` with `g0 := postIret k`, no `Ready`
premise. Trap-phase premises are split by view: `dw` only off table pages
(there raw and view agree), and `adR` says A's guest run plus trap changed
guarded table-page words of the raw memory only in A/D bits
(`Same (Mt a) (M0 a)`). `adR` replaces the old `ad`, which related raw `Mt`
to view memory and so could not hold either; the `MSt` model has no raw table
bytes, so this is now an explicit premise on raw memory.

Remaining gaps: no decoded semantics of the supervisor `MOV CR3`/`IRETQ` path
(the IRET is `cpl := 3`), `NoGlobalUser k`, `k.reg 0`, and `adR` are premises,
plus those of `entryB_load_src` (`Pre`, `FlagsOnly`, `EarlySrc` keys, `UserTrace`). -/
namespace FormLang.Architecture.ServicePilotIretReady
open Backend.X64 Backend.X64.Dispatch.Low X86
open X86.Ni (Same)
open BootInterrupt (regs)
open BootCacheWalk (Ready tableWordView)
open BootByteWalk (Bytes word)
open ServicePilotWitnessElf (pilot)
open ServicePilotLoadedRun (load)
open ServicePilotCallerReady (runPre setup yieldTail FlagsOnly)
open ServicePilotEarlyPath (Pre runOps path)
open ServicePilotIretFields (iretCheck iretOutcome gdt gdtLimit)
open ServicePilotPublishB (pilotSite)
open ServicePilotFrameBLoad (Guard)
open ServicePilotKeptBoot (EarlyKey runG)
open ServicePilotKeptMasked (Masked KeepsM KeptMasked)
open ServicePilotEarlyStores (EarlySrc UserTrace)
open ServicePilotTenantB (pathT restorePathB)
open ServicePilotOnlyBRestore (saved slotOf)
open Sys.KBootPages (Tenant jobCR3)

/-! ## The old premise is unsatisfiable -/

theorem raw_word_ne : ¬ Same (BootCacheWalk.byteImageMem pilot (259*4096 + 1))
    (Sys.KBootPages.entry pilot 259 1) := by
  simp only [BootCacheWalk.byteImageMem, Sys.KBootPages.entry, ServicePilotWitnessElf.pilotView.le,
    Same]
  decide +kernel

/-- `Ready pilot .a` never holds on raw early-store memory (`entryB_load_src` is vacuous). -/
theorem raw_not_ready {ram : Bytes} (Le : List (Nat × Nat)) (hLe : ∀ q ∈ Le, EarlyKey q.1)
    (g0 : MSt) (hg0 : g0.mem = Le.foldl (fun m q => X86.upd m q.1 q.2) (word (load pilot ram))) :
    ¬ Ready pilot .a g0 := by
  intro r
  have t := r.live.tables .a 0 (by decide) 1 (by decide)
  have g : Guard (259*4096 + 1) := by unfold Guard; omega
  have k := ServicePilotKeptBoot.early_keeps (word (load pilot ram)) Le hLe _ g
  rw [← hg0] at k
  have c := ServicePilotFrameBLoad.guard_cold g (by omega) (by omega) ram
  simp only [Sys.KBootPages.root] at t
  rw [show (259 + 0) * 4096 + 1 = 259*4096 + 1 from rfl, k, c] at t
  exact raw_word_ne t

/-! ## Bridge -/

instance : DecidablePred Masked := fun a => by unfold Masked; infer_instance

/-- Guest `MSt` view of raw memory: table-word view on table pages. -/
def view (M : Nat → Nat) (a : Nat) : Nat := if Masked a then tableWordView M a else M a

theorem view_off {M : Nat → Nat} {a : Nat} (n : ¬ Masked a) : view M a = M a := by
  simp only [view, n, ite_false]

theorem view_tables {M : Nat → Nat} {ram : Bytes} (kt : KeptMasked M ram) :
    BootCacheLive.Tables pilot (view M) := by
  intro t l hl i hi
  have bytes := (ServicePilotKeptMasked.loadedBM_of_kept kt).1.1
  have m : Masked ((Sys.KBootPages.root t + l) * 4096 + i) := by
    unfold Masked; cases t <;> simp only [Sys.KBootPages.root] <;> omega
  simp only [view, m, ite_true]
  rw [BootCacheWalk.tableWordView_interprets M t l hl i hi]
  exact bytes t l hl i hi

/-- Supervisor `movCr3 r0` then IRET (`cpl := 3`). -/
def postIret (k : MSt) : MSt := ServicePilotReadyDerive.entered k 0

theorem pilot_accept : Sys.KBootPages.accept pilot = true := ServicePilotWitnessElf.pilot_pages

/-- `Ready pilot .a` after the IRET into A, from the loaded memory. -/
theorem ready_postIret {M : Nat → Nat} {ram : Bytes} (kt : KeptMasked M ram) (k : MSt)
    (hm : k.mem = view M) (g : BootCache.NoGlobalUser k) (sel : k.reg 0 = jobCR3 pilot .a)
    (rip : Nat) (c : Sys.X86Trap.canonical rip) :
    Ready pilot .a (postIret k) ∧ (postIret k).cr3 = jobCR3 pilot .a ∧
      iretCheck gdt gdtLimit 0 ⟨rip, 0x23, 0x202, 0x205000, 0x1b⟩ = true ∧
      iretOutcome ⟨rip, 0x23, 0x202, 0x205000, 0x1b⟩ = ((postIret k).cpl, 1, 0) := by
  have tb : BootCacheLive.Tables pilot k.mem := hm ▸ view_tables kt
  have ip := ServicePilotIretFields.iret_pilot rip c
  refine ⟨ServicePilotReadyDerive.entered_ready pilot_accept tb g sel, ?_, ip.1, ip.2⟩
  have bound : jobCR3 pilot .a < 2^63 := by
    have c := pilot_accept
    simp only [Sys.KBootPages.accept, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at c
    rw [c.2 .a (by simp)]; decide
  show k.reg 0 % 2^63 = _
  rw [sel, Nat.mod_eq_of_lt bound]

/-- Same, with the IRET checked against an in-memory GDT (`ImageGdt`). -/
theorem ready_postIret_mem {M : Nat → Nat} {ram : Bytes} (kt : KeptMasked M ram) (k : MSt)
    (hm : k.mem = view M) (g : BootCache.NoGlobalUser k) (sel : k.reg 0 = jobCR3 pilot .a)
    {m : Nat → Nat} (hg : ServicePilotGdtStable.ImageGdt m) (rip : Nat)
    (c : Sys.X86Trap.canonical rip) :
    Ready pilot .a (postIret k) ∧ (postIret k).cr3 = jobCR3 pilot .a ∧
      iretCheck (fun i => m (ServicePilotGdtStable.gdtLo + 8*i)) (m 0x1010a8 % 2^16) 0
        ⟨rip, 0x23, 0x202, 0x205000, 0x1b⟩ = true ∧
      iretOutcome ⟨rip, 0x23, 0x202, 0x205000, 0x1b⟩ = ((postIret k).cpl, 1, 0) := by
  obtain ⟨r, cr, -, o⟩ := ready_postIret kt k hm g sel rip c
  exact ⟨r, cr, (ServicePilotGdtStable.iret_mem hg rip c).1, o⟩

/-! ## Restated composition -/

/-- `entryB_load_src` with `Ready pilot .a g0` derived at the IRET into A. -/
theorem entryB_load_iret {s zf : XSt} {ram : Bytes}
    (Le : List (Nat × Nat)) (hLe : ∀ q ∈ Le, EarlySrc q.1)
    (k : MSt) (hk : k.mem = view (Le.foldl (fun m q => X86.upd m q.1 q.2) (word (load pilot ram))))
    (g : BootCache.NoGlobalUser k) (sel : k.reg 0 = jobCR3 pilot .a)
    (G : List Insn) (gu : UserTrace G (postIret k))
    (Mt : Nat → Nat) (gt : BootGate.Gate)
    (dw : ∀ a, ¬ Masked a → ¬ ServicePilotDenied.Writable .a a → Mt a = (runG G (postIret k)).mem a)
    (adR : ∀ a, Guard a → Masked a →
      Same (Mt a) (Le.foldl (fun m q => X86.upd m q.1 q.2) (word (load pilot ram)) a))
    (hs : s.m.mem = [((0x10cfd0:Nat),(0:Nat)),(0x10cfc8, BootGate.vector gt)].foldl
      (fun m q => X86.upd m q.1 q.2) Mt)
    (p : Pre s) (flags : FlagsOnly (runPre setup (runOps path s)) zf) :
    let x0 := runPre yieldTail zf
    let si := BootCallSite.issue pilotSite x0
    ∃ z, XSteps Dispatch.program 0 si 24 z (7 + Dispatch.ticks (si.m.mem (8*si.r 6)) + 6) ∧
      let y := exec1 .ret z
      let raw := y.m.mem
      let kb := ServicePilotReadyDerive.supervisor pilot raw .b
      BootCallSite.nextPC pilotSite y = 0x100337 ∧
      ∃ s0 st u, pathT pilot ((BootCallSite.reload pilotSite y).r 0) raw kb = some (s0, u) ∧
        restorePathB pilot raw kb = some (st, u) ∧
        Ready pilot .b st ∧ st.cr3 = jobCR3 pilot .b ∧ st.cpl = 3 ∧
        u = ⟨0x200000, 0x23, 0x202, 0x205000, 0x1b⟩ ∧
        (∀ g ∈ regs, st.reg g = saved raw (slotOf g)) ∧
        iretCheck gdt gdtLimit 0 ⟨u.rip, u.cs, u.rflags, u.rsp, u.ss⟩ = true := by
  let M0 := Le.foldl (fun m q => X86.upd m q.1 q.2) (word (load pilot ram))
  have e1 : KeptMasked M0 ram :=
    ServicePilotKeptMasked.early_masked _ Le (fun q hq => ServicePilotEarlyStores.early_src_key (hLe q hq))
  have r0 := (ready_postIret e1 k hk g sel 0 (Or.inl (by decide))).1
  have gr := ServicePilotKeptMasked.guest_run_masked G _ (ServicePilotEarlyStores.guestReady_of G _ r0 gu)
  have km : KeepsM M0 Mt := by
    intro a ga
    refine ⟨adR a ga, fun n => ?_⟩
    by_cases w : ServicePilotDenied.Writable .a a
    · exact absurd (ServicePilotKeptMasked.tableByte_masked (ServicePilotKeptBoot.writable_guard w ga)) n
    · rw [dw a n w, (gr a ga).2 n]
      show k.mem a = M0 a
      rw [hk]; exact view_off n
  have tr := km.trans (ServicePilotKeptMasked.early_masked Mt _ (ServicePilotKeptBoot.stub_keys gt))
  rw [← hs] at tr
  exact ServicePilotKeptMasked.entryB_runM p (e1.trans tr) flags

#print axioms raw_not_ready
#print axioms view_tables
#print axioms ready_postIret
#print axioms ready_postIret_mem
#print axioms entryB_load_iret

end FormLang.Architecture.ServicePilotIretReady
