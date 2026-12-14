import FormLang.Architecture.ServicePilotEntryBWitness

/-! `entryB_load_iret` with a nonempty guest trace.

`ServicePilotEntryBWitness.iret_witness` instantiated `entryB_load_iret` only
with `G = []`. Here tenant A runs `callTrace`, an abstraction of the first guest
instruction at VA 0x200000 (file offset 0x19000, `CALL 0x200030`,
`ServicePilotGuestIf.listing`): load the new stack slot `0x205000 - 8` and the
return address `0x200005` into registers, store (`st`), then read the slot back
(`ld`, the load the matching `RET` performs). Every premise holds:

* `UserTrace callTrace (postIret k)`: the store address `0x204ff8 < KBASE`.
* No premise blocks a nonempty trace. `dw` constrains the trap memory `Mt` only
  off `Masked` and off `Writable .a`, and `adR` only on guarded `Masked` words,
  where it relates raw `Mt` to raw `M0`. The walks' A/D writes land in the
  *view* memory (`postIret k`'s table words), which no premise relates to `Mt`;
  so `adR` is met by the raw trap memory keeping `M0` on table pages
  (`trapMem`), and the A/D writes do not have to be tracked. The theorem
  statement therefore needs no repair.
* `trapMem` agrees with the guest run off `Masked` except at `current`
  (0x101128, `Writable .a`), where the trap delivery installs
  `token false`, as `Pre` requires.

Gaps: the guest trace is an abstraction of the CALL (the `Insn` model has no
decoded x86 semantics); `trapMem` is chosen, not derived from a modeled
delivery; that the store translates (`xlate` hits) on the real tables is not
shown, only that it is a legal user step. -/
namespace FormLang.Architecture.ServicePilotIretTrace
open Backend.X64 Backend.X64.Dispatch.Low X86
open X86.Ni (Same)
open BootByteWalk (Bytes word)
open ServicePilotWitnessElf (pilot)
open ServicePilotLoadedRun (load)
open ServicePilotCallerReady (runPre setup FlagsOnly)
open ServicePilotEarlyPath (Pre runOps path)
open ServicePilotFrameBLoad (Guard)
open ServicePilotKeptBoot (runG)
open ServicePilotKeptMasked (Masked)
open ServicePilotIretReady (postIret)
open ServicePilotEntryBWitness (Le0 M0 k0 stub tlbState tlb_hits pre_of le0_src)
open Sys.KBootPages (jobCR3)

/-- `CALL 0x200030` at 0x200000 (push 0x200005 at RSP-8 = 0x204ff8), then the
read-back of the pushed slot. -/
def callTrace : List Insn := [.mov 4 0x204ff8, .mov 5 0x200005, .st 4 5, .ld 6 4]

theorem callTrace_user (k : MSt) : ServicePilotEarlyStores.UserTrace callTrace (postIret k) := by
  refine ⟨trivial, trivial, ?_, trivial, trivial⟩
  show (step (.mov 5 0x200005) (step (.mov 4 0x204ff8) (postIret k)).1).1.reg 4 < KBASE
  simp only [step, X86.upd, KBASE]
  simp only [show ¬ (4:Nat) = 5 by decide, ite_false, ite_true]; decide

instance : DecidablePred Masked := fun a => by unfold Masked; infer_instance

/-- Raw memory after the trap: `M0` on table pages, `token false` at `current`,
the guest run elsewhere. -/
def trapMem (ram : Bytes) (k : MSt) (G : List Insn) (a : Nat) : Nat :=
  if Masked a then M0 ram a
  else if a = 0x101128 then BootPair.token false else (runG G (postIret k)).mem a

theorem trapMem_cur (ram : Bytes) (k : MSt) (G : List Insn) :
    trapMem ram k G 0x101128 = BootPair.token false := by
  unfold trapMem
  simp only [show ¬ Masked 0x101128 by unfold Masked; decide, ite_false, ite_true]

def st1 (ram : Bytes) (gt : BootGate.Gate) (G : List Insn) : XSt :=
  { m := { tlbState ram with mem := stub gt (trapMem ram (k0 ram) G), reg := fun _ => 0x10cfc8 } }

theorem stub_at (Q : Nat → Nat) (w : Nat) :
    [((0x10cfd0:Nat),(0:Nat)),(0x10cfc8, w)].foldl (fun m q => X86.upd m q.1 q.2) Q 0x101128 =
      Q 0x101128 := by
  simp only [List.foldl, X86.upd]; rfl

theorem iret_trace_witness (ram : Bytes) (gt : BootGate.Gate) :
    let G := callTrace
    let k := k0 ram
    let Mt := trapMem ram k G
    let s := st1 ram gt G
    G ≠ [] ∧
    (∀ q ∈ Le0, ServicePilotEarlyStores.EarlySrc q.1) ∧
    k.mem = ServicePilotIretReady.view (Le0.foldl (fun m q => X86.upd m q.1 q.2) (word (load pilot ram))) ∧
    BootCache.NoGlobalUser k ∧ k.reg 0 = jobCR3 pilot .a ∧
    ServicePilotEarlyStores.UserTrace G (postIret k) ∧
    (∀ a, ¬ Masked a → ¬ ServicePilotDenied.Writable .a a → Mt a = (runG G (postIret k)).mem a) ∧
    (∀ a, Guard a → Masked a →
      Same (Mt a) (Le0.foldl (fun m q => X86.upd m q.1 q.2) (word (load pilot ram)) a)) ∧
    s.m.mem = [((0x10cfd0:Nat),(0:Nat)),(0x10cfc8, BootGate.vector gt)].foldl
      (fun m q => X86.upd m q.1 q.2) Mt ∧
    Pre s ∧ FlagsOnly (runPre setup (runOps path s)) (runPre setup (runOps path s)) := by
  refine ⟨by simp [callTrace], le0_src, rfl, (by intro v e h; simp [k0] at h), rfl,
    callTrace_user _, fun a n w => ?_, fun a _ m => ?_, rfl,
    pre_of (tlb_hits ram).1 (tlb_hits ram).2 ((stub_at _ _).trans (trapMem_cur _ _ _)), rfl, rfl⟩
  · have hc : a ≠ 0x101128 := fun e => w (Or.inr (Or.inl e))
    simp only [trapMem, n, hc, ite_false]
  · simp only [trapMem, m, ite_true]; exact Same.refl _

/-- The conclusion of `entryB_load_iret` with the nonempty `callTrace`. -/
example (ram : Bytes) (gt : BootGate.Gate) :=
  let w := iret_trace_witness ram gt
  ServicePilotIretReady.entryB_load_iret Le0 w.2.1 (k0 ram) w.2.2.1 w.2.2.2.1 w.2.2.2.2.1
    callTrace w.2.2.2.2.2.1 _ gt w.2.2.2.2.2.2.1 w.2.2.2.2.2.2.2.1 w.2.2.2.2.2.2.2.2.1
    w.2.2.2.2.2.2.2.2.2.1 w.2.2.2.2.2.2.2.2.2.2

#print axioms callTrace_user
#print axioms iret_trace_witness

end FormLang.Architecture.ServicePilotIretTrace
