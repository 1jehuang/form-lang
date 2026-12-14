import FormLang.Architecture.ServicePilotAdKeep
import FormLang.Architecture.ServicePilotTableBridge

/-! `Kept` up to A/D bits on table cells: B entry from the load with no `ADKeep`.

`ServicePilotAdKeep` showed `ADKeep .a` is false on the pilot: A's tables lie in
`Guard` and a cold walk sets A bits there. Here `Kept` (exact equality with the
loaded image on every `Guard` word) is weakened to `KeptMasked`: on the table
area `Masked` = [0x103000,0x107000) ∪ [0x10d000,0x111000) (both tenants' table
pages, word- and byte-addressed views alike) only `X86.Ni.Same` (equal except
A/D bits) is required; the other guarded words (B's slot 0x113000, record word
0x113008, A's peer word 0x109010, B's frame 0x116fd8..0x117000) stay exact.

Results:
* `KeepsM` (reflexive, transitive, implied by `Keeps`), `KeptMasked`.
* `guest_step_masked` / `guest_run_masked`: from `BootCacheWalk.Ready b t s`
  alone, every CPL3 step (hence a run) satisfies `KeepsM` (no `ADKeep`). Walk
  writes are `Same` (`BootCacheLive.xlate_same`); outside `Masked` they are
  equalities because a translation writes only `TableByte t` or the walk's leaf,
  and the leaf is in a table window (`ServicePilotTlbProject.walkFrom_addr`).
* `early_masked`, `trap_masked`: early stores and trap delivery
  (`delivered_writes` shape, A/D-only on A's table pages) keep `KeepsM`.
* `LoadedBM` (byte tables up to `Same`, exact B record word) replaces `LoadedB`;
  `restored_rawM`, `entryB_rawM`, `entryB_imageM` reprove the B restore/IRET
  chain from it: everything the chain reads in the table area goes through
  `ServicePilotTableBridge.ByteTables`, which is A/D insensitive; the other words
  read (record word, frame slots 17..21, saved GPR slots, `next`, peer word,
  B slot) are not table cells. `iretCheck` reads only the frame words.
* `run_keptM`, `entryB_runM`: `ServicePilotFrameBLoad.run_kept`/`entryB_run`
  under `KeptMasked`.
* `entryB_load_masked`: B entry from the load through early stores, A's guest
  run and trap delivery, premised on `Ready` per guest step only (`GuestReady`),
  no `ADKeep`, no `Fixed`.

Remaining premises of `entryB_load_masked`:
* `Pre s`, `FlagsOnly` (as in `ServicePilotEarlyPath`);
* early stores as an explicit key list (`EarlyKey`), no decoded `_start`/
  enter_guest trace;
* `GuestReady b .a G g0`: `Ready` at every guest step (store preservation of
  `Ready` is not proved in `BootCacheWalk`);
* trap phase in `delivered_writes` shape, with A/D-only change (`Same`) on
  guarded A table bytes (`ad`); not derived from a delivery trace; DMA/NMI/SMI
  excluded. -/
namespace FormLang.Architecture.ServicePilotKeptMasked
open Backend.X64 Backend.X64.Dispatch.Low X86
open X86.Ni (Same)
open BootPair (token result slot)
open BootInterrupt (frame regs)
open BootCacheWalk (byteImageMem Ready)
open BootByteWalk (Bytes word)
open ServicePilotWitnessElf (pilot)
open ServicePilotLoadedRun (load)
open ServicePilotCallerReady (runPre setup yieldTail FlagsOnly)
open ServicePilotEarlyPath (Pre runOps path)
open ServicePilotIretFields (iretCheck gdt gdtLimit)
open ServicePilotPublishB (pilotSite)
open ServicePilotFrameBLoad (Guard Unguarded targets_apart guard_cold frameB_loaded)
open ServicePilotKeptBoot (Keeps EarlyKey runG early_keeps stub_keys reach_not_guard
  writable_guard)
open ServicePilotAdKeep (GuestReady)
open ServicePilotTenantB (pathT pathB restorePathB restoreXB restoreLB)
open ServicePilotOnlyBRestore (saved slotOf)
open ServicePilotTableBridge (ByteTables)
open Sys.KBootPages (Tenant jobCR3)

/-! ## The masked relation -/

/-- Both tenants' table pages. -/
def Masked (a : Nat) : Prop := (0x103000 ≤ a ∧ a < 0x107000) ∨ (0x10d000 ≤ a ∧ a < 0x111000)

/-- `M'` agrees with `M` on guarded words, up to A/D bits on `Masked` ones. -/
def KeepsM (M M' : Nat → Nat) : Prop :=
  ∀ a, Guard a → (Masked a → Same (M' a) (M a)) ∧ (¬ Masked a → M' a = M a)

theorem KeepsM.refl (M : Nat → Nat) : KeepsM M M := fun _ _ => ⟨fun _ => Same.refl _, fun _ => rfl⟩

theorem KeepsM.trans {M N P : Nat → Nat} (h : KeepsM M N) (g : KeepsM N P) : KeepsM M P :=
  fun a ga => ⟨fun m => ((g a ga).1 m).trans ((h a ga).1 m),
    fun m => ((g a ga).2 m).trans ((h a ga).2 m)⟩

theorem KeepsM.of_keeps {M N : Nat → Nat} (h : Keeps M N) : KeepsM M N :=
  fun a ga => ⟨fun _ => by rw [h a ga]; exact Same.refl _, fun _ => h a ga⟩

/-- Handler-entry invariant: masked agreement with the loaded image. -/
def KeptMasked (M : Nat → Nat) (ram : Bytes) : Prop := KeepsM (word (load pilot ram)) M

theorem keptM_eq {M : Nat → Nat} {ram : Bytes} (h : KeptMasked M ram) {a : Nat} (g : Guard a)
    (n : ¬ Masked a) : M a = word (load pilot ram) a := (h a g).2 n

theorem keptM_of_eq {M M' : Nat → Nat} {ram : Bytes} (h : KeptMasked M ram)
    (e : ∀ a, Guard a → M' a = M a) : KeptMasked M' ram :=
  h.trans (KeepsM.of_keeps e)

theorem keptM_upd {M : Nat → Nat} {ram : Bytes} (h : KeptMasked M ram) {a : Nat} (na : ¬ Guard a)
    (v : Nat) : KeptMasked (X86.upd M a v) ram :=
  keptM_of_eq h (fun b g => by
    have : b ≠ a := fun e => na (e ▸ g)
    simp only [X86.upd, this, ite_false])

theorem tableByte_masked {t : Tenant} {a : Nat} (h : ServicePilotDenied.TableByte t a) : Masked a := by
  unfold ServicePilotDenied.TableByte at h; unfold Masked
  cases t <;> simp only [Sys.KBootPages.root] at h <;> omega

theorem win_masked {a : Nat} (h : ServicePilotTlbProject.Win a) : Masked a := by
  have k := ServicePilotTableBridge.win_tableKey h
  unfold ServicePilotTableBridge.TableKey at k; unfold Masked; omega

/-! ## (2) Guest steps under `Ready` -/

/-- One translation: `Same` everywhere, equal off `Masked`. -/
theorem xlate_masked {b : ByteArray} {t : Tenant} {s : MSt} (h : Ready b t s)
    (va : Nat) (wr : Bool) (a : Nat) :
    Same ((xlate s va wr).2.2.2 a) (s.mem a) ∧ (¬ Masked a → (xlate s va wr).2.2.2 a = s.mem a) := by
  refine ⟨BootCacheLive.xlate_same s va wr a, fun n => ?_⟩
  rcases ServicePilotKeptBoot.xlate_mem h va wr a with e | e | ⟨L, c, m, hw, rfl⟩
  · exact e
  · exact absurd (tableByte_masked e) n
  · exact absurd (win_masked (ServicePilotTlbProject.walkFrom_addr h.live h.psc va L (by rw [hw])))
      n

/-- Every guarded word after a step is its old value or a translation's value. -/
theorem step_guard {b : ByteArray} {t : Tenant} {s : MSt} (h : Ready b t s) (op : Insn)
    (a : Nat) (g : Guard a) :
    (step op s).1.mem a = s.mem a ∨ ∃ va wr, (step op s).1.mem a = (xlate s va wr).2.2.2 a := by
  cases op with
  | ld rd ra =>
    right; refine ⟨s.reg ra, false, ?_⟩
    simp only [step]
    generalize xlate s (s.reg ra) false = x
    rcases x with ⟨_ | pa, tl, c, mm⟩ <;> rfl
  | st ra rs =>
    right; refine ⟨s.reg ra, true, ?_⟩
    have reach : ∀ pa, (xlate s (s.reg ra) true).1 = some pa → a ≠ pa := fun pa ok e =>
      reach_not_guard (ServicePilotStackResidue.xlate_reach h ok) (e ▸ g)
    simp only [step]
    generalize xlate s (s.reg ra) true = x at reach ⊢
    rcases x with ⟨_ | pa, tl, c, mm⟩
    · rfl
    · simp only [X86.upd, reach pa rfl, ite_false]
  | wrmsr => left; simp only [step]; split <;> (try split) <;> rfl
  | _ => left; rfl

/-- Every guest step from `Ready` keeps the masked invariant; no `ADKeep`. -/
theorem guest_step_masked {b : ByteArray} {t : Tenant} {s : MSt} (h : Ready b t s) (op : Insn) :
    KeepsM s.mem (step op s).1.mem := by
  intro a g
  rcases step_guard h op a g with e | ⟨va, wr, e⟩
  · rw [e]; exact (KeepsM.refl _ a g)
  · rw [e]; exact ⟨fun _ => (xlate_masked h va wr a).1, (xlate_masked h va wr a).2⟩

theorem guest_run_masked {b : ByteArray} {t : Tenant} :
    ∀ (L : List Insn) (s : MSt), GuestReady b t L s → KeepsM s.mem (runG L s).mem
  | [], s, _ => KeepsM.refl s.mem
  | op :: L, _, ⟨r, ok⟩ => (guest_step_masked r op).trans (guest_run_masked L _ ok)

/-! ## (1), (3) Early stores and trap delivery -/

theorem early_masked (M : Nat → Nat) (L : List (Nat × Nat)) (hL : ∀ p ∈ L, EarlyKey p.1) :
    KeepsM M (L.foldl (fun m p => X86.upd m p.1 p.2) M) :=
  KeepsM.of_keeps (early_keeps M L hL)

/-- `delivered_writes` shape, A/D-only on A's guarded table bytes. -/
theorem trap_masked {t : Tenant} {M M' : Nat → Nat}
    (dw : ∀ a, ¬ ServicePilotDenied.Writable t a → M' a = M a)
    (ad : ∀ a, Guard a → ServicePilotDenied.TableByte t a → Same (M' a) (M a)) : KeepsM M M' := by
  intro a g
  by_cases w : ServicePilotDenied.Writable t a
  · have tb := writable_guard w g
    exact ⟨fun _ => ad a g tb, fun n => absurd (tableByte_masked tb) n⟩
  · rw [dw a w]; exact KeepsM.refl _ a g

theorem trap_stub_masked {t : Tenant} {M M' : Nat → Nat} (gt : BootGate.Gate)
    (dw : ∀ a, ¬ ServicePilotDenied.Writable t a → M' a = M a)
    (ad : ∀ a, Guard a → ServicePilotDenied.TableByte t a → Same (M' a) (M a)) :
    KeepsM M ([((0x10cfd0:Nat),(0:Nat)),(0x10cfc8, BootGate.vector gt)].foldl
      (fun m p => X86.upd m p.1 p.2) M') :=
  (trap_masked dw ad).trans (early_masked M' _ (stub_keys gt))

/-! ## B restore chain from A/D-insensitive loader facts -/

/-- `LoadedB` with table cells only up to A/D bits. -/
def LoadedBM (b : ByteArray) (raw : Nat → Nat) : Prop :=
  ByteTables b raw ∧ raw (token true + 8) = byteImageMem b (token true + 8)

theorem loadedBM_of {b : ByteArray} {raw : Nat → Nat} (l : ServicePilotOnlyB.LoadedB b raw) :
    LoadedBM b raw := ⟨ServicePilotOnlyB.byteTablesB l, l.2⟩

theorem restored_rawM {b : ByteArray} (ok : ServicePilotOnly.check b = true) {raw : Nat → Nat}
    (l : LoadedBM b raw) (cs : raw (frame true + 8*18) % 4 = 3) (r : Nat) :
    let k := ServicePilotReadyDerive.supervisor b raw .b
    ∃ s u, restorePathB b raw k = some (s, u) ∧ restoreXB b raw k = some (s, u) ∧
      restoreLB b raw r k = some (s, u) ∧ Ready b .b s ∧ s.cr3 = jobCR3 b .b ∧
      s.cpl = 3 ∧ s.mem = k.mem ∧ u = ⟨saved raw 17, saved raw 18, saved raw 19,
        saved raw 20, saved raw 21⟩ ∧
      (∀ g ∈ regs, s.reg g = saved raw (slotOf g)) := by
  intro k
  have pages := ServicePilotOnly.pages ok
  obtain ⟨s, u, h, rd, c, lv, m, hu⟩ := ServicePilotOnlyB.path_readyB ok raw k (saved raw)
    (l.2.trans (ServicePilotOnlyB.record_rootB b)) (fun _ _ _ => rfl) cs
    (ServicePilotReadyClose.supervisor_tables l.1 .b)
    (ServicePilotReadyClose.supervisor_noGlobal _ .b)
  have hp : restorePathB b raw k =
      some ({s with reg := ServicePilotGprRestore.popAt raw (frame true) regs.reverse 0 s.reg}, u) := by
    simp only [restorePathB, h, Option.map_some]
  exact ⟨_, u, hp, (ServicePilotTenantB.restoreXB_eq pages raw k).trans hp,
    (ServicePilotTenantB.restoreLB_eq pages l.1 r k).trans hp,
    ServicePilotGprRestore.ready_withReg rd _, c, lv, m, hu,
    ServicePilotOnlyBRestore.popped_saved raw s.reg⟩

theorem entryB_rawM {b : ByteArray} (ok : ServicePilotOnly.check b = true) {raw : Nat → Nat}
    (l : LoadedBM b raw) (cs : raw (frame true + 8*18) % 4 = 3) {z : XSt}
    (hit : Dispatch.Low.Hit z.m (8*result) false) (held : z.m.mem (8*result) = token true) :
    let k := ServicePilotReadyDerive.supervisor b raw .b
    BootCallSite.nextPC ServicePilotPublishB.pilotSite z = 0x100337 ∧
    ∃ s0 s u, pathT b ((BootCallSite.reload ServicePilotPublishB.pilotSite z).r 0) raw k =
        some (s0, u) ∧
      restorePathB b raw k = some (s, u) ∧
      Ready b .b s ∧ s.cr3 = jobCR3 b .b ∧ s.cpl = 3 ∧
      u = ⟨saved raw 17, saved raw 18, saved raw 19, saved raw 20, saved raw 21⟩ ∧
      (∀ g ∈ regs, s.reg g = saved raw (slotOf g)) := by
  intro k
  obtain ⟨-, -, n, eq⟩ :=
    ServicePilotPublishB.publish_path (ServicePilotOnly.publishB ok) hit held raw k
  obtain ⟨s0, u, h, -, -, -, -, hu⟩ := ServicePilotOnlyB.path_readyB ok raw k (saved raw)
    (l.2.trans (ServicePilotOnlyB.record_rootB b)) (fun _ _ _ => rfl) cs
    (ServicePilotReadyClose.supervisor_tables l.1 .b)
    (ServicePilotReadyClose.supervisor_noGlobal _ .b)
  obtain ⟨s, u', h1, -, -, rd, c, lv, -, hu', sv⟩ := restored_rawM ok l cs 0
  have hp : restorePathB b raw k =
      some ({s0 with reg := ServicePilotGprRestore.popAt raw (frame true) regs.reverse 0 s0.reg}, u) := by
    simp only [restorePathB, h, Option.map_some]
  rw [hp, Option.some.injEq, Prod.mk.injEq] at h1
  obtain ⟨hs, rfl⟩ := h1
  exact ⟨n, s0, s, u, eq.trans h, hp.trans (by rw [hs]), rd, c, lv, hu', sv⟩

theorem entryB_imageM {raw : Nat → Nat} (l : LoadedBM pilot raw)
    (fr : ∀ k, 17 ≤ k → k ≤ 21 → raw (frame true + 8*k) = byteImageMem pilot (frame true + 8*k))
    {z : XSt}
    (hit : Dispatch.Low.Hit z.m (8*result) false) (held : z.m.mem (8*result) = token true) :
    let k := ServicePilotReadyDerive.supervisor pilot raw .b
    BootCallSite.nextPC ServicePilotPublishB.pilotSite z = 0x100337 ∧
    ∃ s0 s u, pathT pilot ((BootCallSite.reload ServicePilotPublishB.pilotSite z).r 0) raw k =
        some (s0, u) ∧
      restorePathB pilot raw k = some (s, u) ∧
      Ready pilot .b s ∧ s.cr3 = jobCR3 pilot .b ∧ s.cpl = 3 ∧
      u = ⟨0x200000, 0x23, 0x202, 0x205000, 0x1b⟩ ∧
      (∀ g ∈ regs, s.reg g = saved raw (slotOf g)) ∧
      iretCheck gdt gdtLimit 0 ⟨u.rip, u.cs, u.rflags, u.rsp, u.ss⟩ = true := by
  intro k
  obtain ⟨-, h17, h18, h19, h20, h21⟩ := ServicePilotIretFields.frameB_image
  have r17 := (fr 17 (by omega) (by omega)).trans h17
  have r18 := (fr 18 (by omega) (by omega)).trans h18
  have r19 := (fr 19 (by omega) (by omega)).trans h19
  have r20 := (fr 20 (by omega) (by omega)).trans h20
  have r21 := (fr 21 (by omega) (by omega)).trans h21
  obtain ⟨n, s0, s, u, hT, hr, rd, c, lv, hu, sv⟩ :=
    entryB_rawM ServicePilotWitnessElf.pilot_check l (by rw [r18]) hit held
  have hu' : u = ⟨0x200000, 0x23, 0x202, 0x205000, 0x1b⟩ := by
    rw [hu]; unfold ServicePilotOnlyBRestore.saved; rw [r17, r18, r19, r20, r21]
  refine ⟨n, s0, s, u, hT, hr, rd, c, lv, hu', sv, ?_⟩
  subst hu'
  exact (ServicePilotIretFields.iret_pilot 0x200000 (Or.inl (by omega))).1

/-! ## The handler run under `KeptMasked` -/

theorem run_keptM {s zf : XSt} {ram : Bytes} (p : Pre s) (k : KeptMasked s.m.mem ram)
    (flags : FlagsOnly (runPre setup (runOps path s)) zf) :
    let x0 := runPre yieldTail zf
    let si := BootCallSite.issue pilotSite x0
    ∃ z, XSteps Dispatch.program 0 si 24 z (7 + Dispatch.ticks (si.m.mem (8*si.r 6)) + 6) ∧
      (exec1 .ret z).m.mem (8*result) = token true ∧
      Hit (exec1 .ret z).m (8*result) false ∧
      KeptMasked (exec1 .ret z).m.mem ram := by
  intro x0 si
  have peer : s.m.mem (token false + 0x10) = token true := by
    rw [keptM_eq k (by unfold Guard; decide) (by unfold Masked; decide)]
    exact ServicePilotCallerReady.peer_loaded ram
  obtain ⟨fr, -⟩ := ServicePilotEarlyPath.path_frame p
  obtain ⟨r, -, mem0⟩ :=
    ServicePilotCallerReady.yield_run (ServicePilotEarlyPath.path_entry p peer) flags
  have k0 : KeptMasked x0.m.mem ram := keptM_of_eq k (fun a g => by
    rw [mem0]; exact fr a (by unfold Guard at g; omega))
  obtain ⟨-, rcx, s6, -, e, sv, mem⟩ := ServicePilotSiteRun.entered r
  have kI : KeptMasked si.m.mem ram := by
    change KeptMasked (BootCallSite.issue pilotSite x0).m.mem ram
    rw [mem]; exact keptM_upd k0 (targets_apart (by unfold Unguarded; decide)) _
  have sel : Architecture.BootDispatch.pick (si.r 2) (si.m.mem (8*si.r 6)) = token true := by
    have w : si.m.mem (8*si.r 6) = token true := by
      rw [s6, keptM_eq kI (by unfold Guard; decide) (by unfold Masked; decide)]
      exact ServicePilotSiteRun.peer_cold ram
    rw [w, Architecture.BootDispatch.pick, ite_eq_right (by simp [token])]
  obtain ⟨z, run, -, -, -, -, -, out, hits⟩ :=
    Dispatch.Low.wrapped e (UInt64.ofNat pilotSite.callee) sv
  have held : (exec1 .ret z).m.mem (8*result) = token true := by
    change z.m.mem (8*result) = _
    have o := e.destOut
    rw [rcx] at o
    rw [out _ o, Dispatch.Low.writes, rcx]
    simp only [X86.upd]; exact sel
  have hit : Hit (exec1 .ret z).m (8*result) false := by
    have d := e.dest
    rw [rcx] at d
    exact ServicePilotNextStore.readable (hits _ _ d)
  refine ⟨z, run, held, hit, ?_⟩
  change KeptMasked z.m.mem ram
  have rsp : si.r RSP = 0x10cf48 := (BootCallSite.issued (x := x0) r).2.1
  have r7 : si.r 7 = slot false := (BootCallSite.issued (x := x0) r).1.1
  refine keptM_of_eq kI (fun a g => ?_)
  rw [out a (by unfold Dispatch.Low.Outside; rw [rsp]; unfold Guard at g; omega)]
  unfold Dispatch.Low.writes
  rw [r7, rcx]
  have n1 : a ≠ 8*result := by unfold Guard at g; unfold result; omega
  have n2 : a ≠ 8*slot false := by unfold Guard at g; unfold slot token; simp at g ⊢; omega
  simp only [X86.upd, n1, n2, ite_false]
  rfl

/-- `KeptMasked` gives the B loader facts and frame words on the post-run memory. -/
theorem loadedBM_of_kept {raw : Nat → Nat} {ram : Bytes} (kz : KeptMasked raw ram) :
    LoadedBM pilot raw ∧
      ∀ k, 17 ≤ k → k ≤ 21 → raw (frame true + 8*k) = byteImageMem pilot (frame true + 8*k) := by
  refine ⟨⟨fun t l hl i hi => ?_, ?_⟩, fun j lo hi => ?_⟩
  · have c := ServicePilotTableRun.cell_of (t := t) hl hi
    have cr := ServicePilotTableRun.cell_range c
    have g : Guard ((Sys.KBootPages.root t + l)*4096 + 8*i) := by unfold Guard; omega
    have sm := (kz _ g).1 (by unfold Masked; omega)
    rw [guard_cold g (by omega) (by omega) ram] at sm
    exact sm.trans (ServicePilotTableBridge.byteTables_image pilot t l hl i hi)
  · have g : Guard (token true + 8) := by unfold Guard; decide
    rw [keptM_eq kz g (by unfold Masked; decide)]; exact guard_cold g (by decide) (by decide) ram
  · have hf : frame true = 0x116f50 := by decide
    rw [keptM_eq kz (by unfold Guard; rw [hf]; omega) (by unfold Masked; rw [hf]; omega)]
    exact frameB_loaded ram j lo hi

/-- `ServicePilotFrameBLoad.entryB_run` under the masked invariant. -/
theorem entryB_runM {s zf : XSt} {ram : Bytes} (p : Pre s) (k : KeptMasked s.m.mem ram)
    (flags : FlagsOnly (runPre setup (runOps path s)) zf) :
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
  intro x0 si
  obtain ⟨z, run, held, hit, kz⟩ := run_keptM p k flags
  obtain ⟨l, fr⟩ := loadedBM_of_kept kz
  exact ⟨z, run, entryB_imageM l fr hit held⟩

/-! ## Composition from the load -/

/-- B entry from the loader through early stores, A's guest run (only `Ready` per
step: no `ADKeep`, no `Fixed`) and trap delivery (A/D-only on A's tables). -/
theorem entryB_load_masked {s zf : XSt} {ram : Bytes} {b : ByteArray}
    (Le : List (Nat × Nat)) (hLe : ∀ q ∈ Le, EarlyKey q.1)
    (g0 : MSt) (hg0 : g0.mem = Le.foldl (fun m q => X86.upd m q.1 q.2) (word (load pilot ram)))
    (G : List Insn) (gok : GuestReady b .a G g0)
    (Mt : Nat → Nat) (gt : BootGate.Gate)
    (dw : ∀ a, ¬ ServicePilotDenied.Writable .a a → Mt a = (runG G g0).mem a)
    (ad : ∀ a, Guard a → ServicePilotDenied.TableByte .a a → Same (Mt a) ((runG G g0).mem a))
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
  have e1 := early_masked (word (load pilot ram)) Le hLe
  rw [← hg0] at e1
  have tr := trap_stub_masked gt dw ad
  rw [← hs] at tr
  exact entryB_runM p ((e1.trans (guest_run_masked G g0 gok)).trans tr) flags

#print axioms guest_step_masked
#print axioms guest_run_masked
#print axioms trap_stub_masked
#print axioms entryB_imageM
#print axioms run_keptM
#print axioms entryB_runM
#print axioms entryB_load_masked

end FormLang.Architecture.ServicePilotKeptMasked
