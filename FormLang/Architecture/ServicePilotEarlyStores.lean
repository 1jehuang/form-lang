import FormLang.Architecture.ServicePilotKeptMasked
import FormLang.Architecture.ServicePilotEnterDepth
import FormLang.Architecture.BootCacheData

/-! Fewer premises for `ServicePilotKeptMasked.entryB_load_masked`.

Two premises of `entryB_load_masked` are narrowed.

(1) Early store keys. `entryB_load_masked` takes any store list whose keys are
`EarlyKey`. Here keys must come from a named source (`EarlySrc`) tied to decoded
pilot bytes where they exist:
* `staging`: the address of a write on some decoded path of A's staging slice
  (`ServicePilotIretFields.runAll stagingSlice`, the runner of `stagingA`);
* `pilotSp`: 0x117010, the only `mayWrite` target of enter_guest
  (`ServicePilotEnterDepth.enter_store`);
* `enterPush`: a callee-saved push of enter_guest, at depth `d < savedDepth`
  (= 48, `enter_store` gives the store at depth `savedDepth`) below an entry
  RSP `r0` inside the enter_guest stack [0x117020+48, 0x11b020];
* `current`: the record pointer 0x101128 (runtime store read by the handler,
  `ServicePilotEarlyPath`);
* `tss`: `_start`'s TSS descriptor patch 0x10109a..0x10109f
  (`ServicePilotIretFields.tss_patch_apart`).
`early_src_key`: every source is an `EarlyKey`.

(2) `Ready` per guest step. `GuestReady` (Ready at every step) follows from
`Ready` at the first guest state and a per-step condition `UserStep` that holds
for CPL3-legal data instructions: `mov`, `add`, `lfence`, `ld`, and `st` to a
user-range address (`< KBASE`, as `BootCacheData.Ready.store` needs, since the
model's direct map bypasses CPL). `invlpg`, `invpcid`, `movCr3`, `wrmsr` are
privileged (#GP at CPL3 in hardware, not modeled by `X86.step`) and excluded.
`guestReady_of`: `Ready b t s ∧ UserTrace b t L s → GuestReady b t L s`. The
`UserTrace` condition is on evaluated registers (as `BootCacheData.LowTrace`).

`entryB_load_src`: `entryB_load_masked` with `EarlySrc` keys and
`Ready b .a g0` + `UserTrace` in place of `GuestReady`.

Remaining premises:
* `Pre s`, `FlagsOnly` (as in `ServicePilotEarlyPath`);
* the early store list itself: there is still no decoded semantic trace of
  `_start` or of enter_guest's register-pointer stores (`REP MOVSQ/STOSQ`), so
  that every early store has an `EarlySrc` key is assumed per store; enter_guest's
  entry RSP range is assumed;
* `Ready pilot .a g0` at the first guest state (CR3 = A's root, tables, PSC,
  TLB, CPL3): not derived from the post-IRET `XSt` (no `XSt`→`MSt` bridge for
  the IRET to A);
* `UserTrace`: the guest uses only unprivileged data instructions with
  user-range store addresses;
* trap phase in `delivered_writes` shape with A/D-only change on A table bytes
  (unchanged from `entryB_load_masked`). -/
namespace FormLang.Architecture.ServicePilotEarlyStores
open Backend.X64 Backend.X64.Dispatch.Low X86
open X86.Ni (Same)
open BootPair (token result slot)
open BootInterrupt (frame regs)
open BootCacheWalk (Ready)
open BootByteWalk (Bytes word)
open ServicePilotWitnessElf (pilot)
open ServicePilotLoadedRun (load)
open ServicePilotCallerReady (runPre setup yieldTail FlagsOnly)
open ServicePilotEarlyPath (Pre runOps path)
open ServicePilotIretFields (iretCheck gdt gdtLimit runAll stagingSlice)
open ServicePilotPublishB (pilotSite)
open ServicePilotFrameBLoad (Guard Unguarded)
open ServicePilotKeptBoot (EarlyKey runG)
open ServicePilotAdKeep (GuestReady)
open ServicePilotTenantB (pathT restorePathB)
open ServicePilotOnlyBRestore (saved slotOf)
open Sys.KBootPages (Tenant jobCR3)

/-! ## (1) Early store sources -/

theorem savedDepth_eq : ServicePilotRetCheck.savedDepth = 48 := rfl

/-- Where an early store key comes from. -/
inductive EarlySrc : Nat → Prop
  | staging {a : Nat} (o : Nat × Option Nat × ServicePilotIretFields.Writes)
      (ho : o ∈ runAll stagingSlice 32 0 none []) (w : Option Nat × Option Nat)
      (hw : w ∈ o.2.2) (ha : w.1 = some a) : EarlySrc a
  | pilotSp : EarlySrc 0x117010
  | enterPush {a : Nat} (r0 d : Nat) (lo : 0x117020 + 48 ≤ r0) (hi : r0 ≤ 0x11b020)
      (hd : (d : Int) + 8 ≤ ServicePilotRetCheck.savedDepth) (ha : r0 - 8 - d ≤ a ∧ a < r0 - d) :
      EarlySrc a
  | current : EarlySrc 0x101128
  | tss {a : Nat} (h : 0x10109a ≤ a ∧ a < 0x1010a0) : EarlySrc a

theorem early_src_key {a : Nat} (h : EarlySrc a) : EarlyKey a := by
  cases h with
  | staging o ho w hw ha =>
    obtain ⟨a', e, k⟩ := ServicePilotKeptBoot.staging_early o ho w hw
    rw [ha, Option.some.injEq] at e; exact e ▸ k
  | pilotSp => exact ServicePilotKeptBoot.enter_keys _ (Or.inl rfl)
  | enterPush r0 d lo hi hd ha =>
    rw [savedDepth_eq] at hd
    exact ServicePilotKeptBoot.enter_keys _ (Or.inr (by omega))
  | current => exact Or.inl (by unfold Unguarded; omega)
  | tss h => exact Or.inr h

/-! ## (2) `Ready` along unprivileged guest steps -/

/-- CPL3-legal data instruction, with a user-range store address. -/
def UserStep (s : MSt) : Insn → Prop
  | .mov _ _ | .add _ _ _ | .ld _ _ | .lfence => True
  | .st ra _ => s.reg ra < KBASE
  | _ => False

def UserTrace : List Insn → MSt → Prop
  | [], _ => True
  | op :: L, s => UserStep s op ∧ UserTrace L (step op s).1

theorem ready_step {b : ByteArray} {t : Tenant} {s : MSt} (h : Ready b t s) (op : Insn)
    (u : UserStep s op) : Ready b t (step op s).1 := by
  cases op with
  | mov rd v => exact ServicePilotGprRestore.ready_withReg h _
  | add rd a c => exact ServicePilotGprRestore.ready_withReg h _
  | ld rd ra => exact h.load rd ra
  | st ra rs => exact BootCacheData.Ready.store h ra rs u
  | lfence => exact h
  | _ => exact u.elim

theorem guestReady_of {b : ByteArray} {t : Tenant} :
    ∀ (L : List Insn) (s : MSt), Ready b t s → UserTrace L s → GuestReady b t L s
  | [], _, _, _ => trivial
  | op :: L, _, r, ⟨u, ok⟩ => ⟨r, guestReady_of L _ (ready_step r op u) ok⟩

/-! ## Restated composition -/

/-- `entryB_load_masked` with early keys from named sources and `Ready` only at
the first guest state plus unprivileged guest steps. -/
theorem entryB_load_src {s zf : XSt} {ram : Bytes} {b : ByteArray}
    (Le : List (Nat × Nat)) (hLe : ∀ q ∈ Le, EarlySrc q.1)
    (g0 : MSt) (hg0 : g0.mem = Le.foldl (fun m q => X86.upd m q.1 q.2) (word (load pilot ram)))
    (r0 : Ready b .a g0) (G : List Insn) (gu : UserTrace G g0)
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
        iretCheck gdt gdtLimit 0 ⟨u.rip, u.cs, u.rflags, u.rsp, u.ss⟩ = true :=
  ServicePilotKeptMasked.entryB_load_masked Le (fun q hq => early_src_key (hLe q hq)) g0 hg0 G
    (guestReady_of G g0 r0 gu) Mt gt dw ad hs p flags

#print axioms early_src_key
#print axioms guestReady_of
#print axioms entryB_load_src

end FormLang.Architecture.ServicePilotEarlyStores
