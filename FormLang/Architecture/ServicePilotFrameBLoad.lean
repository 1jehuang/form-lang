import FormLang.Architecture.ServicePilotEarlyPath
import FormLang.Architecture.ServicePilotIretFields
import FormLang.Architecture.ServicePilotStoreTargets

/-! B's saved IRET frame from the real loader run, kept to B entry.

`ServicePilotIretFields.entryB_image` needs the B frame slots 17..21
(0x116fd8..0x117000) to hold the image words. Here they come from the
header-driven loader run `ServicePilotLoadedRun.load pilot ram` (the slots lie in
the file-backed data range, `cold`), and the stores of the composed handler path
are shown to miss them, so B entry holds on the memory the run actually produces
(no `buildB` fixture, no separate `raw`).

Guarded words (`Guard`): the table cells (`ServicePilotTableRun.Cell` range
0x103000..0x107000, 0x10d000..0x111000), B's slot 0x113000 and record word
0x113008, A's peer word 0x109010, and B's frame 0x116fd8..0x117000. `Kept M ram`:
`M` agrees on them with the loaded image.

Results:
* `frameB_loaded`: in the loaded RAM, B's slots 17..21 are the image words
  (0x200000, 0x23, 0x202, 0x205000, 0x1b), for any initial RAM.
* `kept_loaded`, `kept_upd`: the loaded memory is `Kept`; a store to an
  unguarded key keeps it.
* `targets_apart`: every `ServicePilotStoreTargets` region (arenaA, frameA,
  savedSP, superStack, mailbox/staging of the 0x11bba0 controller), the early
  path's stack words 0x10cf48..0x10cfc8, the dispatcher frame
  `[0x10cf48-48, 0x10cf50)`, A's slot 0x109000, `next` 0x101130 and the runtime
  record pointer 0x101128 are unguarded. `stores_keep`: hence any list of such
  stores keeps `Kept`.
* `run_kept`: from the handler entry 0x100239 (`EarlyPath.Pre`) on `Kept`
  memory, the early path, setup, flag-only compares, yield tail, site CALL,
  pinned dispatcher run and RET leave `Kept` memory, `next` = token true with a
  read hit.
* `entryB_run`: composed: on the memory after that run, publish, resume, MOV CR3,
  POPs and IRETQ give B `Ready`, CPL 3, IRET words = image frame
  (0x200000, 0x23, 0x202, 0x205000, 0x1b) passing `iretCheck` against the image GDT.
* `entryB_loaded`: instance where the handler-entry memory is the loaded image
  except at the unguarded record pointer 0x101128 (the runtime store of A's
  record, which `Pre` requires).

Remaining premises / gaps (named):
* `Pre s` (record pointer 0x101128 = token false, RSP check, TLB hits) and
  `FlagsOnly` for the compare chain, as in `ServicePilotEarlyPath`;
* between loading and the handler entry (A's enter_guest, A's guest run): only
  the region classification of `ServicePilotStoreTargets` is used
  (`targets_apart`, `stores_keep` over the explicit list of store keys); there
  is no single semantic trace from load through A's guest run, and guest/DMA
  writes are out of scope (`ServicePilotRestore.protected_region`); the
  `Kept` premise of `entryB_run` is where that is assumed;
* model boundaries of the used files (projected semantics, no fetch/interrupts). -/
namespace FormLang.Architecture.ServicePilotFrameBLoad
open Backend.X64 Backend.X64.Dispatch.Low X86
open BootPair (token result slot resume)
open BootInterrupt (frame regs)
open BootCacheWalk (byteImageMem)
open BootByteWalk (Bytes word)
open ServicePilotWitnessElf (pilot pilotView)
open ServicePilotLoadedRun (load cold pilot_segments)
open ServicePilotCallerReady (runPre setup yieldTail FlagsOnly)
open ServicePilotEarlyPath (Pre runOps path)
open ServicePilotIretFields (iretCheck gdt gdtLimit frameB_image)
open ServicePilotPublishB (pilotSite)
open Architecture.BootDispatch (pick)

/-! ## Loaded frame words -/

theorem frameB_loaded (ram : Bytes) :
    ∀ k, 17 ≤ k → k ≤ 21 → word (load pilot ram) (frame true + 8*k) =
      byteImageMem pilot (frame true + 8*k) := by
  intro k lo hi
  have hf : frame true = 0x116f50 := by decide
  exact cold pilot_segments ram _ (by rw [hf]; omega) (by rw [hf]; omega)

/-! ## Guarded words -/

def Guard (a : Nat) : Prop :=
  (0x103000 ≤ a ∧ a < 0x107000) ∨ (0x10d000 ≤ a ∧ a < 0x111000) ∨ a = 0x113000 ∨
    a = 0x113008 ∨ a = 0x109010 ∨ (0x116fd8 ≤ a ∧ a < 0x117000)

def Kept (M : Nat → Nat) (ram : Bytes) : Prop := ∀ a, Guard a → M a = word (load pilot ram) a

theorem kept_loaded (ram : Bytes) : Kept (word (load pilot ram)) ram := fun _ _ => rfl

theorem kept_upd {M : Nat → Nat} {ram : Bytes} (h : Kept M ram) {a : Nat} (na : ¬ Guard a)
    (v : Nat) : Kept (X86.upd M a v) ram := by
  intro b g
  have : b ≠ a := fun e => na (e ▸ g)
  simp only [X86.upd, this, ite_false]; exact h b g

theorem kept_of_eq {M M' : Nat → Nat} {ram : Bytes} (h : Kept M ram)
    (e : ∀ a, Guard a → M' a = M a) : Kept M' ram := fun a g => (e a g).trans (h a g)

/-- Store keys of `ServicePilotStoreTargets` regions and of the composed path. -/
def Unguarded (a : Nat) : Prop :=
  (0x107000 ≤ a ∧ a < 0x109000) ∨ (0x10cf50 ≤ a ∧ a < 0x10d000) ∨
    (0x117010 ≤ a ∧ a < 0x117018) ∨ (0x117020 ≤ a ∧ a < 0x11b020) ∨
    (0x11bba0 ≤ a ∧ a < 0x11bba0 + 2656) ∨ (0x10cf48 - 48 ≤ a ∧ a < 0x10cfc8) ∨
    a = 0x109000 ∨ a = 0x101130 ∨ a = 0x101128

theorem targets_apart {a : Nat} (h : Unguarded a) : ¬ Guard a := by
  unfold Unguarded at h; unfold Guard; omega

/-- The StoreTargets regions are exactly these ranges. -/
theorem regions :
    ServicePilotStoreTargets.arenaA = (0x107000, 0x109000) ∧
    ServicePilotStoreTargets.frameA = (0x10cf50, 0x10d000) ∧
    ServicePilotStoreTargets.savedSP = (0x117010, 0x117018) ∧
    ServicePilotStoreTargets.superStack = (0x117020, 0x11b020) ∧
    ServicePilotStoreTargets.mailbox 0x11bba0 = (0x11bba0, 0x11bba0 + 608) ∧
    ServicePilotStoreTargets.staging 0x11bba0 = (0x11bba0 + 608, 0x11bba0 + 2656) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Any sequence of stores to unguarded keys keeps `Kept`. -/
theorem stores_keep {M : Nat → Nat} {ram : Bytes} (h : Kept M ram) :
    ∀ (L : List (Nat × Nat)), (∀ p ∈ L, Unguarded p.1) →
      Kept (L.foldl (fun m p => X86.upd m p.1 p.2) M) ram
  | [], _ => h
  | p :: L, hL => by
    have h1 := kept_upd h (targets_apart (hL p (by simp))) p.2
    exact stores_keep h1 L (fun q hq => hL q (by simp [hq]))

/-! ## The run -/

theorem guard_cold {a : Nat} (_g : Guard a) (lo : 0x101000 ≤ a) (hi : a + 8 ≤ 0x117000) (ram : Bytes) :
    word (load pilot ram) a = byteImageMem pilot a := cold pilot_segments ram a lo hi

/-- From handler entry on `Kept` memory to the RET of the dispatcher. -/
theorem run_kept {s zf : XSt} {ram : Bytes} (p : Pre s) (k : Kept s.m.mem ram)
    (flags : FlagsOnly (runPre setup (runOps path s)) zf) :
    let x0 := runPre yieldTail zf
    let si := BootCallSite.issue pilotSite x0
    BootCallSite.Ready x0 false true ∧ x0.zf = false ∧
    ∃ z, XSteps Dispatch.program 0 si 24 z (7 + Dispatch.ticks (si.m.mem (8*si.r 6)) + 6) ∧
      (exec1 .ret z).m.mem (8*result) = token true ∧
      Hit (exec1 .ret z).m (8*result) false ∧
      Kept (exec1 .ret z).m.mem ram := by
  intro x0 si
  have peer : s.m.mem (token false + 0x10) = token true := by
    rw [k _ (by unfold Guard; decide)]; exact ServicePilotCallerReady.peer_loaded ram
  obtain ⟨fr, -⟩ := ServicePilotEarlyPath.path_frame p
  obtain ⟨r, zf0, mem0⟩ := ServicePilotCallerReady.yield_run (ServicePilotEarlyPath.path_entry p peer) flags
  have k0 : Kept x0.m.mem ram := kept_of_eq k (fun a g => by
    rw [mem0]; exact fr a (by unfold Guard at g; omega))
  obtain ⟨-, rcx, s6, -, e, sv, mem⟩ := ServicePilotSiteRun.entered r
  have kI : Kept si.m.mem ram := by
    change Kept (BootCallSite.issue pilotSite x0).m.mem ram
    rw [mem]; exact kept_upd k0 (targets_apart (by unfold Unguarded; decide)) _
  have sel : pick (si.r 2) (si.m.mem (8*si.r 6)) = token true := by
    have w : si.m.mem (8*si.r 6) = token true := by
      rw [s6, kI _ (by unfold Guard; decide)]; exact ServicePilotSiteRun.peer_cold ram
    rw [w, pick, ite_eq_right (by simp [token])]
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
  refine ⟨r, zf0, z, run, held, hit, ?_⟩
  change Kept z.m.mem ram
  have rsp : si.r RSP = 0x10cf48 := (BootCallSite.issued (x := x0) r).2.1
  have r7 : si.r 7 = slot false := by
    have := (BootCallSite.issued (x := x0) r).1.1
    exact this
  intro a g
  rw [out a (by unfold Dispatch.Low.Outside; rw [rsp]; unfold Guard at g; omega)]
  unfold Dispatch.Low.writes
  rw [r7, rcx]
  have n1 : a ≠ 8*result := by unfold Guard at g; unfold result; omega
  have n2 : a ≠ 8*slot false := by unfold Guard at g; unfold slot token; simp at g ⊢; omega
  simp only [X86.upd, n1, n2, ite_false]
  exact kI a g

/-- Premise-free-in-frame B entry: on the memory produced by the composed run,
B is `Ready` at CPL 3 with the image IRET words, passing the IRETQ checks. -/
theorem entryB_run {s zf : XSt} {ram : Bytes} (p : Pre s) (k : Kept s.m.mem ram)
    (flags : FlagsOnly (runPre setup (runOps path s)) zf) :
    let x0 := runPre yieldTail zf
    let si := BootCallSite.issue pilotSite x0
    ∃ z, XSteps Dispatch.program 0 si 24 z (7 + Dispatch.ticks (si.m.mem (8*si.r 6)) + 6) ∧
      let y := exec1 .ret z
      let raw := y.m.mem
      let kb := ServicePilotReadyDerive.supervisor pilot raw .b
      BootCallSite.nextPC pilotSite y = 0x100337 ∧
      ∃ s0 st u, ServicePilotTenantB.pathT pilot ((BootCallSite.reload pilotSite y).r 0) raw kb =
          some (s0, u) ∧
        ServicePilotTenantB.restorePathB pilot raw kb = some (st, u) ∧
        BootCacheWalk.Ready pilot .b st ∧ st.cr3 = Sys.KBootPages.jobCR3 pilot .b ∧ st.cpl = 3 ∧
        u = ⟨0x200000, 0x23, 0x202, 0x205000, 0x1b⟩ ∧
        (∀ g ∈ regs, st.reg g = ServicePilotOnlyBRestore.saved raw (ServicePilotOnlyBRestore.slotOf g)) ∧
        iretCheck gdt gdtLimit 0 ⟨u.rip, u.cs, u.rflags, u.rsp, u.ss⟩ = true := by
  intro x0 si
  obtain ⟨-, -, z, run, held, hit, kz⟩ := run_kept p k flags
  refine ⟨z, run, ?_⟩
  intro y raw kb
  have kz : Kept raw ram := kz
  have l : ServicePilotOnlyB.LoadedB pilot raw := by
    refine ⟨fun a c => ?_, ?_⟩
    · have := ServicePilotTableRun.cell_range c
      rw [kz a (by unfold Guard; omega)]; exact guard_cold (by unfold Guard; omega) (by omega) (by omega) ram
    · have g : Guard (token true + 8) := by unfold Guard; decide
      rw [kz _ g]; exact guard_cold g (by decide) (by decide) ram
  have fr : ∀ k, 17 ≤ k → k ≤ 21 → raw (frame true + 8*k) = byteImageMem pilot (frame true + 8*k) := by
    intro j lo hi
    have hf : frame true = 0x116f50 := by decide
    rw [kz _ (by unfold Guard; rw [hf]; omega)]; exact frameB_loaded ram j lo hi
  have n := (ServicePilotPublishB.publish_path
    (ServicePilotOnly.publishB ServicePilotWitnessElf.pilot_check) hit held raw kb).2.2.1
  exact ⟨n, ServicePilotIretFields.entryB_image l fr hit held⟩

/-- Instance: handler-entry memory is the loaded image except at unguarded keys
(e.g. the runtime record pointer 0x101128 that `Pre` needs). -/
theorem entryB_loaded {s zf : XSt} {ram : Bytes} (p : Pre s)
    (m0 : ∀ a, ¬ Unguarded a → s.m.mem a = word (load pilot ram) a)
    (flags : FlagsOnly (runPre setup (runOps path s)) zf) :
    let x0 := runPre yieldTail zf
    let si := BootCallSite.issue pilotSite x0
    ∃ z, XSteps Dispatch.program 0 si 24 z (7 + Dispatch.ticks (si.m.mem (8*si.r 6)) + 6) ∧
      let y := exec1 .ret z
      let raw := y.m.mem
      let kb := ServicePilotReadyDerive.supervisor pilot raw .b
      BootCallSite.nextPC pilotSite y = 0x100337 ∧
      ∃ s0 st u, ServicePilotTenantB.pathT pilot ((BootCallSite.reload pilotSite y).r 0) raw kb =
          some (s0, u) ∧
        ServicePilotTenantB.restorePathB pilot raw kb = some (st, u) ∧
        BootCacheWalk.Ready pilot .b st ∧ st.cr3 = Sys.KBootPages.jobCR3 pilot .b ∧ st.cpl = 3 ∧
        u = ⟨0x200000, 0x23, 0x202, 0x205000, 0x1b⟩ ∧
        (∀ g ∈ regs, st.reg g = ServicePilotOnlyBRestore.saved raw (ServicePilotOnlyBRestore.slotOf g)) ∧
        iretCheck gdt gdtLimit 0 ⟨u.rip, u.cs, u.rflags, u.rsp, u.ss⟩ = true :=
  entryB_run p (fun a g => m0 a (fun u => targets_apart u g)) flags

#print axioms frameB_loaded
#print axioms stores_keep
#print axioms run_kept
#print axioms entryB_run
#print axioms entryB_loaded

end FormLang.Architecture.ServicePilotFrameBLoad
