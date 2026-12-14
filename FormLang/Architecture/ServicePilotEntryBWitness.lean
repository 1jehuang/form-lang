import FormLang.Architecture.ServicePilotIretReady

/-! Vacuity audit of the entryB-from-load compositions.

* `ServicePilotEarlyStores.entryB_load_src` is vacuous for *every* image `b`,
  not only `pilot` (`src_not_ready`): `accept b` forces
  `entry b 259 1 = expected .a 0 1 = 0`, the same value as in `pilot`, and the
  raw loaded word at `259*4096+1` is not `Same` as `0` (`raw_word_ne`).
* `ServicePilotKeptMasked.entryB_load_masked` is non-vacuous: `masked_witness`
  satisfies all premises at once with the empty guest trace (`GuestReady` of
  `[]` is `True`), `Le = [(0x101128, token false)]`, `Mt` the early-store
  memory, and an `XSt` whose TLB is that of `ServicePilotCallerReady.filled`
  after a handler fill (so `Hits`, `Hit 0x117000`), RSP `0x10cfc8`.
  Any nonempty trace would need `Ready _ .a g0` on raw memory, impossible
  by `src_not_ready`, so only `G = []` instantiates it.
* `ServicePilotIretReady.entryB_load_iret` is non-vacuous: `iret_witness`, same
  `XSt`, `k` with memory `view M0`, empty TLB, all registers `jobCR3 pilot .a`,
  `G = []`, `Mt = M0`. -/
namespace FormLang.Architecture.ServicePilotEntryBWitness
open Backend.X64 Backend.X64.Dispatch.Low X86
open X86.Ni (Same)
open BootCacheWalk (Ready)
open BootByteWalk (Bytes word)
open ServicePilotWitnessElf (pilot)
open ServicePilotLoadedRun (load)
open ServicePilotCallerReady (runPre setup FlagsOnly Hits fill filled)
open ServicePilotEarlyPath (Pre runOps path)
open ServicePilotFrameBLoad (Guard)
open ServicePilotKeptBoot (EarlyKey runG)
open ServicePilotEarlyStores (EarlySrc)
open Sys.KBootPages (Tenant jobCR3)

/-! ## `entryB_load_src` is vacuous for every image -/

theorem src_not_ready {b : ByteArray} {ram : Bytes} (Le : List (Nat × Nat))
    (hLe : ∀ q ∈ Le, EarlyKey q.1) (g0 : MSt)
    (hg0 : g0.mem = Le.foldl (fun m q => X86.upd m q.1 q.2) (word (load pilot ram))) :
    ¬ Ready b .a g0 := by
  intro r
  have t := r.live.tables .a 0 (by decide) 1 (by decide)
  have cb := r.live.certified
  simp only [Sys.KBootPages.accept, Bool.and_eq_true] at cb
  have cp := ServicePilotIretReady.pilot_accept
  simp only [Sys.KBootPages.accept, Bool.and_eq_true] at cp
  have e1 := Sys.KBootPages.checked cb.1 .a 0 (by decide) 1 (by decide)
  have e2 := Sys.KBootPages.checked cp.1 .a 0 (by decide) 1 (by decide)
  have g : Guard (259*4096 + 1) := by unfold Guard; omega
  have k := ServicePilotKeptBoot.early_keeps (word (load pilot ram)) Le hLe _ g
  rw [← hg0] at k
  have c := ServicePilotFrameBLoad.guard_cold g (by omega) (by omega) ram
  simp only [Sys.KBootPages.root] at t e1 e2
  rw [show (259 + 0) * 4096 + 1 = 259*4096 + 1 from rfl, k, c, e1, ← e2] at t
  exact ServicePilotIretReady.raw_word_ne t

/-! ## Common witness state -/

def Le0 : List (Nat × Nat) := [(0x101128, BootPair.token false)]

def M0 (ram : Bytes) : Nat → Nat := Le0.foldl (fun m q => X86.upd m q.1 q.2) (word (load pilot ram))

def stub (gt : BootGate.Gate) (Mt : Nat → Nat) : Nat → Nat :=
  [((0x10cfd0:Nat),(0:Nat)),(0x10cfc8, BootGate.vector gt)].foldl (fun m q => X86.upd m q.1 q.2) Mt

/-- Loaded, CPL 0 under A's root, no PSC entries. -/
def base (ram : Bytes) : MSt :=
  { reg := fun _ => 0, mem := word (load pilot ram), cr3 := jobCR3 pilot .a,
    tlb := fun _ _ => none, btb := fun _ => none, specCtrl := 0 }

def tlbState (ram : Bytes) : MSt := filled (fill (base ram) 0x117000 false)

def st0 (ram : Bytes) (gt : BootGate.Gate) : XSt :=
  { m := { tlbState ram with mem := stub gt (M0 ram), reg := fun _ => 0x10cfc8 } }

theorem base_walkable (ram : Bytes) : ServicePilotCallerReady.Walkable (base ram) :=
  ServicePilotCallerReady.walkable_loaded rfl rfl (by show (0:Nat) ≠ 3; decide) (fun _ _ => rfl)

theorem tlb_hits (ram : Bytes) :
    Hits (tlbState ram) ∧ Hit (tlbState ram) 0x117000 false := by
  have w := base_walkable ram
  have w1 := ServicePilotCallerReady.fill_walkable w 0x117000 false
  refine ⟨ServicePilotCallerReady.filled_hits w1, ?_⟩
  have h := ServicePilotCallerReady.handler_hit w
  unfold tlbState filled
  exact ServicePilotCallerReady.fill_keep (ServicePilotCallerReady.fill_keep
    (ServicePilotCallerReady.fill_keep (ServicePilotCallerReady.fill_keep h (by decide))
      (by decide)) (by decide)) (by decide)

/-- `Hit` ignores memory and registers. -/
theorem hit_with {m : MSt} {M R : Nat → Nat} {a : Nat} {w : Bool} (h : Hit m a w) :
    Hit { m with mem := M, reg := R } a w := h

theorem pre_of {T : MSt} (hs : Hits T) (hv : Hit T 0x117000 false) {M : Nat → Nat}
    (hM : M 0x101128 = BootPair.token false) :
    Pre { m := { T with mem := M, reg := fun _ => 0x10cfc8 } } := by
  refine ⟨hM, ?_, ⟨fun w => hit_with (hs.page w), hit_with hs.cur, hit_with hs.other,
    fun w => hit_with (hs.dest w)⟩, hit_with hv⟩
  show 0x10cfc8 - 0x78 = M 0x101128 + 0x3f50
  rw [hM]; decide

theorem stub_ptr_gen (Q : Nat → Nat) (v w : Nat) :
    [((0x10cfd0:Nat),(0:Nat)),(0x10cfc8, w)].foldl (fun m q => X86.upd m q.1 q.2)
      (X86.upd Q 0x101128 v) 0x101128 = v := by
  simp only [List.foldl, X86.upd]; rfl

theorem stub_ptr (ram : Bytes) (gt : BootGate.Gate) :
    stub gt (M0 ram) 0x101128 = BootPair.token false :=
  stub_ptr_gen _ _ _

theorem st0_pre (ram : Bytes) (gt : BootGate.Gate) : Pre (st0 ram gt) :=
  pre_of (tlb_hits ram).1 (tlb_hits ram).2 (stub_ptr ram gt)

theorem le0_key : ∀ q ∈ Le0, EarlyKey q.1 := by
  intro q hq; simp only [Le0, List.mem_singleton] at hq; subst hq
  exact ServicePilotEarlyStores.early_src_key .current

theorem le0_src : ∀ q ∈ Le0, EarlySrc q.1 := by
  intro q hq; simp only [Le0, List.mem_singleton] at hq; subst hq
  exact .current

/-! ## `entryB_load_masked`: all premises satisfied -/

/-- Guest state on raw early-store memory (no guest step). -/
def g0 (ram : Bytes) : MSt := { base ram with mem := M0 ram }

theorem masked_witness (ram : Bytes) (gt : BootGate.Gate) (b : ByteArray) :
    let s := st0 ram gt
    let zf := runPre setup (runOps path s)
    (∀ q ∈ Le0, EarlyKey q.1) ∧
    (g0 ram).mem = Le0.foldl (fun m q => X86.upd m q.1 q.2) (word (load pilot ram)) ∧
    ServicePilotAdKeep.GuestReady b .a [] (g0 ram) ∧
    (∀ a, ¬ ServicePilotDenied.Writable .a a → M0 ram a = (runG [] (g0 ram)).mem a) ∧
    (∀ a, Guard a → ServicePilotDenied.TableByte .a a → Same (M0 ram a) ((runG [] (g0 ram)).mem a)) ∧
    s.m.mem = [((0x10cfd0:Nat),(0:Nat)),(0x10cfc8, BootGate.vector gt)].foldl
      (fun m q => X86.upd m q.1 q.2) (M0 ram) ∧
    Pre s ∧ FlagsOnly (runPre setup (runOps path s)) zf :=
  ⟨le0_key, rfl, trivial, fun _ _ => rfl, fun _ _ _ => Same.refl _, rfl, st0_pre ram gt, rfl, rfl⟩

/-- The conclusion of `entryB_load_masked` is reached on the witness. -/
example (ram : Bytes) (gt : BootGate.Gate) (b : ByteArray) :=
  let w := masked_witness ram gt b
  ServicePilotKeptMasked.entryB_load_masked (b := b) Le0 w.1 (g0 ram) w.2.1 [] w.2.2.1
    (M0 ram) gt w.2.2.2.1 w.2.2.2.2.1 w.2.2.2.2.2.1 w.2.2.2.2.2.2.1 w.2.2.2.2.2.2.2

/-! ## `entryB_load_iret`: all premises satisfied -/

/-- Pre-IRET supervisor state: view memory, empty TLB, CR3 source = A's root. -/
def k0 (ram : Bytes) : MSt :=
  { reg := fun _ => jobCR3 pilot .a, mem := ServicePilotIretReady.view (M0 ram),
    cr3 := jobCR3 pilot .a, tlb := fun _ _ => none, btb := fun _ => none, specCtrl := 0 }

theorem postIret_mem (k : MSt) : (ServicePilotIretReady.postIret k).mem = k.mem := by
  simp [ServicePilotIretReady.postIret, ServicePilotReadyDerive.entered, step]

theorem iret_witness (ram : Bytes) (gt : BootGate.Gate) :
    let s := st0 ram gt
    let k := k0 ram
    (∀ q ∈ Le0, EarlySrc q.1) ∧
    k.mem = ServicePilotIretReady.view (Le0.foldl (fun m q => X86.upd m q.1 q.2) (word (load pilot ram))) ∧
    BootCache.NoGlobalUser k ∧ k.reg 0 = jobCR3 pilot .a ∧
    ServicePilotEarlyStores.UserTrace [] (ServicePilotIretReady.postIret k) ∧
    (∀ a, ¬ ServicePilotKeptMasked.Masked a → ¬ ServicePilotDenied.Writable .a a →
      M0 ram a = (runG [] (ServicePilotIretReady.postIret k)).mem a) ∧
    (∀ a, Guard a → ServicePilotKeptMasked.Masked a →
      Same (M0 ram a) (Le0.foldl (fun m q => X86.upd m q.1 q.2) (word (load pilot ram)) a)) ∧
    s.m.mem = [((0x10cfd0:Nat),(0:Nat)),(0x10cfc8, BootGate.vector gt)].foldl
      (fun m q => X86.upd m q.1 q.2) (M0 ram) ∧
    Pre s ∧ FlagsOnly (runPre setup (runOps path s)) (runPre setup (runOps path s)) := by
  refine ⟨le0_src, rfl, (by intro v e h; simp [k0] at h), rfl, trivial, fun a n _ => ?_,
    fun _ _ _ => Same.refl _, rfl, st0_pre ram gt, rfl, rfl⟩
  show M0 ram a = (ServicePilotIretReady.postIret (k0 ram)).mem a
  rw [postIret_mem]; exact (ServicePilotIretReady.view_off n).symm

example (ram : Bytes) (gt : BootGate.Gate) :=
  let w := iret_witness ram gt
  ServicePilotIretReady.entryB_load_iret Le0 w.1 (k0 ram) w.2.1 w.2.2.1 w.2.2.2.1 []
    w.2.2.2.2.1 (M0 ram) gt w.2.2.2.2.2.1 w.2.2.2.2.2.2.1 w.2.2.2.2.2.2.2.1
    w.2.2.2.2.2.2.2.2.1 w.2.2.2.2.2.2.2.2.2

#print axioms src_not_ready
#print axioms masked_witness
#print axioms iret_witness

end FormLang.Architecture.ServicePilotEntryBWitness
