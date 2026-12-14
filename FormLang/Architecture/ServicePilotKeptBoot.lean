import FormLang.Architecture.ServicePilotFrameBLoad
import FormLang.Architecture.ServicePilotStackResidue

/-! Discharging `ServicePilotFrameBLoad.entryB_run`'s `Kept` premise from the load.

`entryB_run` needs `Kept s.m.mem ram` at the handler entry 0x100239: every
`Guard` word (table cells of both tenants, B's slot/record word, A's peer word,
B's IRET frame) equals the loaded image `word (load pilot ram)`. Between the
loader and that entry, memory is changed by four phases; each is shown to fix
`Guard` words (`Keeps`), and `Keeps` composes.

* (1) boot / staging / enter_guest stores (`early_keeps`): any list of stores
  whose keys are `EarlyKey` (the `Unguarded` ranges of `ServicePilotFrameBLoad`:
  frame A, `pilot_sp` 0x117010, the enter_guest stack [0x117020,0x11b020), the
  record pointer 0x101128, ... plus `_start`'s TSS descriptor patch
  0x10109a..0x10109f). `staging_keys`: every write on every decoded path of
  A's staging bytes (`ServicePilotIretFields.stagingA`'s runner) has a known
  address inside frame A [0x10cf50, 0x10d000), hence `EarlyKey`.
* (2) A's CPL3 guest steps (`guest_step_off`, `guest_run`): on the actual
  `X86.step` projection, from `BootCacheWalk.Ready b .a s`, every instruction
  fixes every `Guard` word outside A's word-addressed table pages
  (`ServicePilotDenied.TableByte .a`): a successful store lands in `Reach .a`
  (`ServicePilotStackResidue.xlate_reach`: shared page or A's private pages),
  which is disjoint from `Guard` (`reach_not_guard`); the walk writes only
  `TableByte .a` (`ServicePilotDenied.walkFrom_writes`).
* (3) trap delivery (`trap_keeps`, `stub_keys`, `hw_frame_keys`): everything
  `ServicePilotDenied.delivered_writes` allows (`Writable .a`) is `TableByte .a`,
  the `current` word 0x101128 or the saved frame, and the last two are unguarded;
  the gate stub stores of `ServicePilotStubScan.delivered` (0x10cfd0, 0x10cfc8,
  `miss_saved`) and the five-slot hardware frame [0x10cfd8,0x10d000) are
  unguarded.
* `entryB_from_load`: composition: if the handler-entry memory is reached from
  `word (load pilot ram)` by `early`, `guest`, `trap` phases each satisfying
  `Keeps`, then the full `entryB_run` conclusion holds.
* `entryB_load_trace`: the instance with explicit stores (early key list), an
  explicit guest instruction list run from `Ready` states, and a trap-phase
  memory relation of `delivered_writes` shape plus the stub stores.

Remaining premises (named):
* `Pre s` and `FlagsOnly` (as in `ServicePilotEarlyPath`);
* `ADKeep`: the hardware A/D-bit writes of A's walks/denials into
  `TableByte .a` (word-addressed X86 view 0x103000..0x106200), and the D-bit
  write at a store walk's leaf address (`Touched`, not shown inside the table
  pages by `walkFrom_writes`), leave the
  guarded byte-layout cells there unchanged. These two address conventions
  overlap on the same `Nat → Nat` map and no lemma relates them; it holds e.g.
  if the walks run on a normalized table view distinct from the raw memory, or
  if the image entries already carry A/D bits;
* the stores of `_start`/boot and enter_guest are given as an explicit key list
  (`EarlyKey` per key): there is no decoded semantic trace of `_start` or of
  enter_guest's register-pointer stores (`REP MOVSQ/STOSQ`), only of A's staging
  slice and the 0x117010 writer (`ServicePilotEnterDepth.unique_writer`);
* `Ready b .a` at every guest step (only `Ready.load` preserves it in
  `BootCacheWalk`, stores are not covered there);
* the trap phase is given in `delivered_writes` form for the memory before
  the stub stores; the link from the CPL3 state to the stub-scanned `St` slot
  memory (byte vs slot addressing) is not stated; DMA/NMI/SMI excluded. -/
namespace FormLang.Architecture.ServicePilotKeptBoot
open Backend.X64 Backend.X64.Dispatch.Low X86
open BootInterrupt (frame regs)
open BootByteWalk (Bytes word)
open ServicePilotWitnessElf (pilot)
open ServicePilotLoadedRun (load)
open ServicePilotCallerReady (runPre setup yieldTail FlagsOnly)
open ServicePilotEarlyPath (Pre runOps path)
open ServicePilotIretFields (iretCheck gdt gdtLimit)
open ServicePilotPublishB (pilotSite)
open ServicePilotFrameBLoad (Guard Kept Unguarded targets_apart)
open Sys.KBootPages (Tenant privateByte)

/-! ## Keeping guarded words -/

/-- `M'` agrees with `M` on every guarded word. -/
def Keeps (M M' : Nat → Nat) : Prop := ∀ a, Guard a → M' a = M a

theorem Keeps.refl (M : Nat → Nat) : Keeps M M := fun _ _ => rfl

theorem Keeps.trans {M N P : Nat → Nat} (h : Keeps M N) (g : Keeps N P) : Keeps M P :=
  fun a ga => (g a ga).trans (h a ga)

theorem kept_of_keeps {M : Nat → Nat} {ram : Bytes} (h : Keeps (word (load pilot ram)) M) :
    Kept M ram := h

theorem keeps_upd (M : Nat → Nat) {a : Nat} (na : ¬ Guard a) (v : Nat) :
    Keeps M (X86.upd M a v) := by
  intro b g
  have : b ≠ a := fun e => na (e ▸ g)
  simp only [X86.upd, this, ite_false]

/-- Any list of stores to unguarded keys keeps the guarded words. -/
theorem keeps_stores (M : Nat → Nat) :
    ∀ (L : List (Nat × Nat)), (∀ p ∈ L, ¬ Guard p.1) →
      Keeps M (L.foldl (fun m p => X86.upd m p.1 p.2) M)
  | [], _ => Keeps.refl M
  | p :: L, hL => by
    have h1 := keeps_upd M (hL p (by simp)) p.2
    exact h1.trans (keeps_stores _ L (fun q hq => hL q (by simp [hq])))

/-! ## (1) Boot, staging and enter_guest stores -/

/-- Keys of the early (pre-guest) stores: `Unguarded` or `_start`'s TSS patch. -/
def EarlyKey (a : Nat) : Prop := Unguarded a ∨ (0x10109a ≤ a ∧ a < 0x1010a0)

theorem early_not_guard {a : Nat} (h : EarlyKey a) : ¬ Guard a := by
  rcases h with h | h
  · exact targets_apart h
  · unfold Guard; omega

theorem early_keeps (M : Nat → Nat) (L : List (Nat × Nat)) (hL : ∀ p ∈ L, EarlyKey p.1) :
    Keeps M (L.foldl (fun m p => X86.upd m p.1 p.2) M) :=
  keeps_stores M L (fun p hp => early_not_guard (hL p hp))

/-- Every write on every decoded path of A's staging slice has a known address
in frame A [0x10cf50, 0x10d000). -/
theorem staging_keys :
    ∀ o ∈ ServicePilotIretFields.runAll ServicePilotIretFields.stagingSlice 32 0 none [],
      ∀ w ∈ o.2.2, w.1.any (fun a => decide (0x10cf50 ≤ a ∧ a < 0x10d000)) = true := by
  simp only [ServicePilotIretFields.stagingSlice, ServicePilotIretFields.bytesAt,
    ServicePilotWitnessElf.pilotView.extract]
  decide +kernel

theorem staging_early :
    ∀ o ∈ ServicePilotIretFields.runAll ServicePilotIretFields.stagingSlice 32 0 none [],
      ∀ w ∈ o.2.2, ∃ a, w.1 = some a ∧ EarlyKey a := by
  intro o ho w hw
  have h := staging_keys o ho w hw
  rcases e : w.1 with _ | a
  · rw [e] at h; cases h
  · rw [e] at h
    simp only [Option.any_some, decide_eq_true_eq] at h
    exact ⟨a, rfl, Or.inl (by unfold Unguarded; omega)⟩

/-- The enter_guest writer of `pilot_sp` (`ServicePilotEnterDepth.enter_store`)
and its callee-saved pushes on [0x117020,0x11b020) hit early keys. -/
theorem enter_keys (a : Nat) (h : a = 0x117010 ∨ (0x117020 ≤ a ∧ a < 0x11b020)) :
    EarlyKey a := Or.inl (by unfold Unguarded; omega)

/-! ## (2) A's CPL3 guest steps -/

theorem reach_not_guard {t : Tenant} {p : Nat} (h : ServicePilotStackResidue.Reach t p) :
    ¬ Guard p := by
  unfold ServicePilotStackResidue.Reach at h; unfold Guard
  cases t <;> simp [privateByte, Sys.KBootPages.root] at h ⊢ <;> omega

/-- Words a translation may write: active table pages, or the leaf entry whose
D bit a store walk sets. -/
def Touched (t : Tenant) (s : MSt) (va : Nat) (a : Nat) : Prop :=
  ServicePilotDenied.TableByte t a ∨ ∃ L c m, walkFrom s va = (some L, c, m) ∧ a = L.addr

/-- Any translation from a live, PSC-sound state writes only `Touched` words. -/
theorem xlate_mem {b : ByteArray} {t : Tenant} {s : MSt} (h : BootCacheWalk.Ready b t s)
    (va : Nat) (wr : Bool) (a : Nat) :
    (xlate s va wr).2.2.2 a = s.mem a ∨ Touched t s va a := by
  have ww := ServicePilotDenied.walkFrom_writes h.live h.psc va a
  by_cases hk : KBASE ≤ va
  · simp [xlate, hk]
  by_cases hh : hitOk s va wr = true
  · simp [xlate, hk, hh]
  rw [show xlate s va wr = xmiss s va wr by simp [xlate, hk, hh]]
  unfold xmiss
  unfold Touched
  generalize e : walkFrom s va = r at ww ⊢
  rcases r with ⟨_ | L, c, m⟩
  · exact ww.imp_right Or.inl
  · dsimp only at ww ⊢
    split
    · by_cases ha : a = L.addr
      · exact Or.inr (Or.inr ⟨L, c, m, rfl, ha⟩)
      · cases wr <;> simp only [Bool.false_eq_true, ite_false, ite_true, X86.upd, ha] <;>
          exact ww.imp_right Or.inl
    · exact ww.imp_right Or.inl

/-- Every CPL3 instruction from `Ready b t` fixes every guarded word outside
the words its translation touches. -/
theorem guest_step_off {b : ByteArray} {t : Tenant} {s : MSt} (h : BootCacheWalk.Ready b t s)
    (op : Insn) (a : Nat) (g : Guard a) (nt : ∀ ra, ¬ Touched t s (s.reg ra) a) :
    (step op s).1.mem a = s.mem a := by
  cases op with
  | ld rd ra =>
    have m := (xlate_mem h (s.reg ra) false a).resolve_right (nt ra)
    simp only [step]
    generalize xlate s (s.reg ra) false = x at m ⊢
    rcases x with ⟨_ | pa, tl, c, mm⟩ <;> exact m
  | st ra rs =>
    have m := (xlate_mem h (s.reg ra) true a).resolve_right (nt ra)
    have reach : ∀ pa, (xlate s (s.reg ra) true).1 = some pa → a ≠ pa := fun pa ok e =>
      reach_not_guard (ServicePilotStackResidue.xlate_reach h ok) (e ▸ g)
    simp only [step]
    generalize xlate s (s.reg ra) true = x at m reach ⊢
    rcases x with ⟨_ | pa, tl, c, mm⟩
    · exact m
    · simp only [X86.upd, reach pa rfl, ite_false]; exact m
  | wrmsr => simp only [step]; split <;> (try split) <;> rfl
  | _ => rfl

/-- A/D-bit premise for one step: guarded words the translation may touch
(A/D bits in `t`'s table pages, the D bit of a store's leaf) are fixed. -/
def ADKeep (t : Tenant) (s s' : MSt) : Prop :=
  ∀ a, Guard a → (∃ ra, Touched t s (s.reg ra) a) → s'.mem a = s.mem a

theorem guest_step {b : ByteArray} {t : Tenant} {s : MSt} (h : BootCacheWalk.Ready b t s)
    (op : Insn) (ad : ADKeep t s (step op s).1) : Keeps s.mem (step op s).1.mem := by
  intro a g
  by_cases nt : ∃ ra, Touched t s (s.reg ra) a
  · exact ad a g nt
  · exact guest_step_off h op a g (fun ra hr => nt ⟨ra, hr⟩)

/-- Run a guest instruction list. -/
def runG : List Insn → MSt → MSt
  | [], s => s
  | op :: L, s => runG L (step op s).1

/-- Per-step premises along a guest run: `Ready` and `ADKeep`. -/
def GuestOk (b : ByteArray) (t : Tenant) : List Insn → MSt → Prop
  | [], _ => True
  | op :: L, s => BootCacheWalk.Ready b t s ∧ ADKeep t s (step op s).1 ∧ GuestOk b t L (step op s).1

theorem guest_run {b : ByteArray} {t : Tenant} :
    ∀ (L : List Insn) (s : MSt), GuestOk b t L s → Keeps s.mem (runG L s).mem
  | [], s, _ => Keeps.refl s.mem
  | op :: L, _, ⟨r, ad, ok⟩ => (guest_step r op ad).trans (guest_run L _ ok)

/-! ## (3) Trap delivery -/

/-- What a denied access's delivery may write is unguarded, or A's table pages. -/
theorem writable_guard {t : Tenant} {a : Nat} (w : ServicePilotDenied.Writable t a)
    (g : Guard a) : ServicePilotDenied.TableByte t a := by
  rcases w with w | w | w
  · exact w
  · exfalso; rw [w] at g; unfold Guard BootInterrupt.current at g; omega
  · exfalso; rw [ServicePilotDenied.frame_val] at w; unfold Guard at g; omega

/-- `delivered_writes` shape plus A/D premise gives `Keeps`. -/
theorem trap_keeps {t : Tenant} {M M' : Nat → Nat}
    (dw : ∀ a, ¬ ServicePilotDenied.Writable t a → M' a = M a)
    (ad : ∀ a, Guard a → ServicePilotDenied.TableByte t a → M' a = M a) : Keeps M M' := by
  intro a g
  by_cases w : ServicePilotDenied.Writable t a
  · exact ad a g (writable_guard w g)
  · exact dw a w

/-- The gate stub stores (`ServicePilotStubScan.delivered`) hit early keys. -/
theorem stub_keys (gt : BootGate.Gate) :
    ∀ p ∈ [((0x10cfd0:Nat),(0:Nat)),(0x10cfc8, BootGate.vector gt)], EarlyKey p.1 := by
  intro p hp
  have := (ServicePilotStubScan.miss_saved gt p hp 0 (by decide))
  exact Or.inl (by unfold Unguarded; omega)

/-- The five-slot hardware frame below RSP0 = 0x10d000 is unguarded. -/
theorem hw_frame_keys (a : Nat) (h : 0x10cfd8 ≤ a ∧ a < 0x10d000) : EarlyKey a :=
  Or.inl (by unfold Unguarded; omega)

/-- With the stub stores appended. -/
theorem trap_stub_keeps {t : Tenant} {M M' : Nat → Nat} (gt : BootGate.Gate)
    (dw : ∀ a, ¬ ServicePilotDenied.Writable t a → M' a = M a)
    (ad : ∀ a, Guard a → ServicePilotDenied.TableByte t a → M' a = M a) :
    Keeps M ([((0x10cfd0:Nat),(0:Nat)),(0x10cfc8, BootGate.vector gt)].foldl
      (fun m p => X86.upd m p.1 p.2) M') :=
  (trap_keeps dw ad).trans (early_keeps M' _ (stub_keys gt))

/-! ## Composition -/

/-- B entry from the loader run through early, guest and trap phases, each keeping
the guarded words. -/
theorem entryB_from_load {s zf : XSt} {ram : Bytes} {M1 M2 : Nat → Nat} (p : Pre s)
    (early : Keeps (word (load pilot ram)) M1) (guest : Keeps M1 M2)
    (trap : Keeps M2 s.m.mem)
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
  ServicePilotFrameBLoad.entryB_run p (kept_of_keeps ((early.trans guest).trans trap)) flags

/-- Instance with explicit phases: early stores `Le` on early keys (boot, A's
staging, enter_guest), A's guest instruction list `G` from an `MSt` whose memory
is the result, then a trap phase of `delivered_writes` shape and the stub
stores, ending at the handler-entry memory. -/
theorem entryB_load_trace {s zf : XSt} {ram : Bytes} {b : ByteArray}
    (Le : List (Nat × Nat)) (hLe : ∀ q ∈ Le, EarlyKey q.1)
    (g0 : MSt) (hg0 : g0.mem = Le.foldl (fun m q => X86.upd m q.1 q.2) (word (load pilot ram)))
    (G : List Insn) (gok : GuestOk b .a G g0)
    (Mt : Nat → Nat) (gt : BootGate.Gate)
    (dw : ∀ a, ¬ ServicePilotDenied.Writable .a a → Mt a = (runG G g0).mem a)
    (ad : ∀ a, Guard a → ServicePilotDenied.TableByte .a a → Mt a = (runG G g0).mem a)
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
      ∃ s0 st u, ServicePilotTenantB.pathT pilot ((BootCallSite.reload pilotSite y).r 0) raw kb =
          some (s0, u) ∧
        ServicePilotTenantB.restorePathB pilot raw kb = some (st, u) ∧
        BootCacheWalk.Ready pilot .b st ∧ st.cr3 = Sys.KBootPages.jobCR3 pilot .b ∧ st.cpl = 3 ∧
        u = ⟨0x200000, 0x23, 0x202, 0x205000, 0x1b⟩ ∧
        (∀ g ∈ regs, st.reg g = ServicePilotOnlyBRestore.saved raw (ServicePilotOnlyBRestore.slotOf g)) ∧
        iretCheck gdt gdtLimit 0 ⟨u.rip, u.cs, u.rflags, u.rsp, u.ss⟩ = true := by
  have e1 := early_keeps (word (load pilot ram)) Le hLe
  rw [← hg0] at e1
  have tr := trap_stub_keeps gt dw ad
  rw [← hs] at tr
  exact entryB_from_load p e1 (guest_run G g0 gok) tr flags

#print axioms staging_keys
#print axioms guest_step_off
#print axioms guest_run
#print axioms trap_stub_keeps
#print axioms entryB_from_load
#print axioms entryB_load_trace

end FormLang.Architecture.ServicePilotKeptBoot
