import FormLang.Architecture.ServicePlatformContinueKeep
import FormLang.Architecture.ServicePlatformShimSafe

/-! The delayed B caller starts with the already decoded LOAD. Its
subsequent translations, three operands and stack store all use the
post-retirement RAM. The warm run below is a register comparison. -/
namespace FormLang.Architecture.ServicePlatformContinueCall
open Backend.X64 Backend.X64ShippedAccept BootByteWalk
open ServicePlatformFirstResume (Output)
open ServicePlatformIntRun (Event)
open ServicePlatformExitReset (output)
open ServicePlatformInitBytes (byte)
open ServicePlatformContinuePaid renaming post → afterB
open ServicePlatformContinueEntry (Resumed)
open ServicePlatformContinueKeep (memory)
open ServicePlatformShimWarm (userAt)
open ServicePlatformShimLive (dataAt Request)
open ServicePlatformShimStep (finishJob Path)
open ServicePlatformShimHeader (oneAt)

variable {B : Nat} {lsr : Nat → Nat} {p : ServiceRun.Pair staged B lsr} {v zr : XSt}
  {a : Event} {scratch : Sys.X86Trap.St} {b : Output}

structure Entered (p : ServiceRun.Pair staged B lsr) (v zr : XSt) (a : Event)
    (scratch : Sys.X86Trap.St) (b : Output) (z : XSt) : Prop where
  resumed : Resumed p v zr a scratch b
  trace : ServicePlatformShimTrace.Trace b (afterB (byte (output zr))) z .b
  matchWarm : ∃ y, Guest.Shim.Run (ServiceLoader.block b.ram 0x200000 80)
    0x200002 (userAt .b b (afterB (byte (output zr)))) 0x200050 y 12 ∧
    Guest.Shim.Post staged .b (ServiceCertificate.job staged .b)
      (userAt .b b (afterB (byte (output zr)))) y ∧ ∀ i, z.r i = y.r i
  entry : Guest.Low.Wrapper.Entry staged .b (ServiceCertificate.job staged .b) z
  body : Guest.Low.Entry staged .b (ServiceCertificate.job staged .b) z
  words : z.m.mem = word (memory zr)
  ptr : z.r 12 = Placement.dataVA .b
  ret : z.m.mem (Guest.Shim.slotPA .b) = 0x200039
  write : Guest.Exit.Writable .b z.m
  page : Request .b (memory zr)
  held : Sys.KBootQuota.Held (ServicePlatformIntQuota.view (memory zr)) true 1 false
  wiped : ∀ j, Sys.KBootPages.privateByte .a j → memory zr j = 0

theorem call (r : Resumed p v zr a scratch b) :
    ∃ z, Entered p v zr a scratch b z ∧
      finishJob .b b (.load 7 0) 4 (afterB (byte (output zr))) = some (z,memory zr) := by
  let m := afterB (byte (output zr))
  have live := ServicePlatformContinueWarm.live r
  have tr := ServicePlatformShimTrace.trace_at .b live r.returned.pc r.returned.fields.user
    (r.returned.switched.root.trans live.root.symm)
  have s := ServicePlatformContinueWarm.start r
  obtain ⟨y,run,warm⟩ := ServicePlatformShimWarm.stage_at .b (out := b) (m := m) s r.returned.shim
  have gp : (userAt .b b m).r GP = 0 := r.returned.fields.regs 15 (by decide)
  obtain ⟨entry,body,regs,words,ptr,ret,wr⟩ := ServicePlatformShimABI.entry_at .b live s warm gp
  exact ⟨_,⟨r,tr,⟨y,run,warm,regs⟩,entry,body,words,ptr,ret,wr,
    (ServicePlatformShimFrame.pages_at live.pages).own,
    ServicePlatformShimFrame.held_at (t := .b) r.held,ServicePlatformShimFrame.clean r.wiped⟩,
    tr.finish_at⟩

/-- Every cut after the first operand, including the final CALL, keeps
A's scrub, B's paid admission and both interrupt frames. -/
theorem safe {z : XSt} (c : Entered p v zr a scratch b z) {pc y n j} :
    let m := afterB (byte (output zr))
    Path 0x200006 (oneAt .b (userAt .b b m) m) (dataAt .b m) pc y n j → j ≤ 11 →
    n = (if j = 11 then memory zr else dataAt .b m) ∧
    (∀ i, Sys.KBootPages.privateByte .a i → n i = 0) ∧
    (∀ i k, k < 22 → word n (BootInterrupt.frame i+8*k) = word m (BootInterrupt.frame i+8*k)) ∧
    Sys.KBootQuota.Held (ServicePlatformIntQuota.view n) true 1 false := by
  intro m pre le
  obtain ⟨eq,off,saved,held⟩ := ServicePlatformShimSafe.safe_at .b
    (ServicePlatformContinueWarm.live c.resumed) c.trace pre le
  refine ⟨eq,?_,saved,held true c.resumed.held⟩
  intro i hi
  refine (off i ?_ ?_).trans (c.resumed.wiped i hi) <;>
    simp only [Sys.KBootPages.privateByte,Guest.Shim.slotPA,Sys.KBootPages.root] at hi ⊢ <;> omega

#print axioms call
#print axioms safe
end FormLang.Architecture.ServicePlatformContinueCall
