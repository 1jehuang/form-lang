import FormLang.Architecture.ServicePlatformShimOutcome
import FormLang.Architecture.ServicePlatformInvokePath
import FormLang.Architecture.ServicePlatformInvokeCuts
import FormLang.Architecture.ServicePlatformInvokeEntry
import FormLang.Architecture.ServicePlatformInvokeLeave
import FormLang.Architecture.ServicePlatformInvokeKeep
import FormLang.Architecture.ServicePlatformInvokeOrigin
import FormLang.Architecture.ServicePlatformInvokeExit

/-! A single RAM trace to the pending exit instruction. The physical
bytes, register projection and source pair are tied at CALL and RET.
Cut guarantees are for guest execution without asynchronous interference. -/
namespace FormLang.Architecture.ServicePlatformInvokeTrace
open Backend.X64 Backend.X64ShippedAccept
open BootByteWalk (Bytes word)
open Guest.Fetch (rip)
open ServicePlatformShim (Called memory)
open ServicePlatformShimReturn (publish)
open ServicePlatformInvokeStep (Live Keeps run leave fetch)
open ServicePlatformInvokeKeep (Protected)
open ServicePlatformInvokePost renaming post → afterStores

variable {ram m : Bytes} {x v z y : XSt} {B : Nat} {lsr gf : Nat → Nat}
  {scratch : Sys.X86Trap.St} {retire : BootInterrupt.Hook}
  {p : ServiceRun.Pair staged B lsr} {o e w q d out}

private theorem input : PairedService.Input staged .a (ServiceCertificate.job staged .a) :=
  ServiceCertificate.inputs (Backend.X64StagedPolicy.staged_certificate
    Backend.X64ShippedPaired.staged_paired staged_receipt) .a

structure ProtectedState (x v : XSt) (m : Bytes) : Prop where
  quota : ∀ a, ServiceLoaderTrace.QuotaKey a → a%8 = 0 → word m a = x.m.mem a
  held : ∀ i, Sys.KBootQuota.Held (ServicePlatformIntQuota.view m) i 1 false
  saved : ∀ i j, j < 22 → word m (BootInterrupt.frame i + 8*j) =
    word (ServicePlatformInitBytes.byte v) (BootInterrupt.frame i + 8*j)
  peer : ∀ a, Sys.KBootPages.privateByte .b a → m a = memory v a
  ra : word m 0x108ff8 = 0x200039

theorem protect (c : Called ram x scratch gf retire p o e w q d v out z)
    (sep : ∀ a, Protected a → m a = memory v a) : ProtectedState x v m := by
  obtain ⟨quota,held,saved,peer,ra⟩ :=
    ServicePlatformInvokeKeep.retain sep c.quota c.held c.saved
  have addr := (congrFun c.words.symm (Guest.Shim.slotPA .a)).trans c.ret
  exact ⟨quota,held,saved,peer,ra.trans addr⟩

structure Trace (p : ServiceRun.Pair staged B lsr) (x v z y : XSt) (m : Bytes) : Prop where
  start : Live z (memory v)
  outcome : ServicePlatformShimOutcome.Outcome x v z y
  body : run 60 0x200050 z (memory v) = some (rip Guest.Low.Wrapper.exitPC,y,m)
  live : Live y m
  keeps : Keeps (memory v) m
  slots : ∀ j (hj : j < saved.length),
    word m (0x108ff8 - 8*(j+1)) = p.a.guest.x.r saved[j]
  ret : leave (rip Guest.Low.Wrapper.exitPC) y m = some (0x200039,exec1 .ret y,m)
  ordered : ServicePlatformInvokeExit.Ordered (exec1 .ret y) m
  words : ∀ a, a%8 = 0 → a ≠ 0x106008 → word (afterStores m) a = (publish y).m.mem a
  final : ProtectedState x v (afterStores m)

private theorem slots (c : Called ram x scratch gf retire p o e w q d v out z)
    (r : ServicePlatformShimOutcome.Outcome x v z y) (h : Live y m) (j : Nat)
    (hj : j < saved.length) : word m (0x108ff8 - 8*(j+1)) = p.a.guest.x.r saved[j] := by
  have s := Guest.Low.Wrapper.slots input c.entry r.run.path j hj
  have addr : Guest.Low.Wrapper.stackPA .a (Guest.Low.Wrapper.top - 8*(j+1)) =
      0x108ff8 - 8*(j+1) := by
    change j < 6 at hj
    change 0x108000 + (0x204ff8 - 8*(j+1) - 0x204000) = _
    omega
  rw [addr] at s
  rw [h.words _ (by omega),s]
  exact ServicePlatformInvokeOrigin.saved c _ (List.getElem_mem hj)

theorem trace (c : Called ram x scratch gf retire p o e w q d v out z)
    (text : ServicePlatformInvokeText.Text (memory v)) : ∃ y m, Trace p x v z y m := by
  obtain ⟨y,r⟩ := ServicePlatformShimOutcome.finish c
  have live := ServicePlatformInvokeEntry.live c text
  obtain ⟨m,body,last,keep,_⟩ := ServicePlatformInvokePath.every_prefix input c.entry live r.run.path
  obtain ⟨ret,rest⟩ := ServicePlatformInvokeLeave.ret last r.ret
  obtain ⟨wr,ptr,ok,val⟩ := ServicePlatformInvokeRegs.sources r.run c.write c.ptr
  exact ⟨y,m,live,r,body,last,keep,slots c r last,ret,
    ServicePlatformInvokeExit.ordered rest ptr ok val,
    ServicePlatformInvokeExit.agree rest wr ptr ok val,
    protect c fun a sep => (ServicePlatformInvokeKeep.off keep a sep).2⟩

theorem run_add (k l pc : Nat) (x : XSt) (m : Bytes) :
    run (k+l) pc x m = (run k pc x m).bind (fun (q,y,b) => run l q y b) := by
  induction k generalizing pc x m with
  | zero => rw [Nat.zero_add, run]; rfl
  | succ k ih =>
    rw [Nat.succ_add,run,run]
    cases h : ServicePlatformInvokeStep.step pc x m with
    | none => rfl
    | some v =>
      obtain ⟨q,y,b⟩ := v
      exact ih q y b

/-- All 61 cuts, including the pending RET. The suffix uses the *same*
final state, not another choice of paired wrapper or a fresh input. -/
theorem cut (c : Called ram x scratch gf retire p o e w q d v out z)
    (r : Trace p x v z y m) (k : Nat) (le : k ≤ 60) :
    ∃ j u b i, XSteps Invoke.program 0 z j u k ∧
      run k 0x200050 z (memory v) = some (rip j,u,b) ∧ Live u b ∧
      Keeps (memory v) b ∧ ProtectedState x v b ∧ fetchX Invoke.program j = some i ∧
      fetch (rip j) u b = some (withRel (relAt Invoke.program j.toNat i) i,blen i,b) ∧
      (k < 60 → i ≠ .ret) ∧ run (60-k) (rip j) u b = some (rip Guest.Low.Wrapper.exitPC,y,m) := by
  obtain ⟨j,u,path,_⟩ := ServicePlatformInvokeCuts.split r.outcome.run.path le
  obtain ⟨b,run₁,h,keep,i,f,read⟩ := ServicePlatformInvokePath.every_prefix input c.entry r.start path
  refine ⟨j,u,b,i,path,run₁,h,keep,protect c (fun a sep =>
    (ServicePlatformInvokeKeep.off keep a sep).1),f,read,?_,?_⟩
  · intro lt
    obtain ⟨_,_,f',_,ne⟩ := ServicePlatformInvokeCuts.before r.outcome.run.path path lt
    exact (Option.some.inj (f'.symm.trans f)) ▸ ne
  · have eq := run_add k (60-k) 0x200050 z (memory v)
    rw [Nat.add_sub_of_le le,r.body,run₁] at eq
    exact eq.symm

#print axioms protect
#print axioms trace
#print axioms run_add
#print axioms cut
end FormLang.Architecture.ServicePlatformInvokeTrace
