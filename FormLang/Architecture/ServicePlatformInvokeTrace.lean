import FormLang.Architecture.ServicePlatformShimOutcome
import FormLang.Architecture.ServicePlatformInvokeBody
import FormLang.Architecture.ServicePlatformInvokeKeep
import FormLang.Architecture.ServicePlatformInvokeOrigin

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

theorem trace (c : Called ram x scratch gf retire p o e w q d v out z)
    (text : ServicePlatformInvokeText.Text (memory v)) : ∃ y m, Trace p x v z y m := by
  obtain ⟨y,r⟩ := ServicePlatformShimOutcome.finish c
  have live := ServicePlatformInvokeEntry.live c text
  obtain ⟨m,t⟩ := ServicePlatformInvokeBody.trace c.entry r.run live r.ret c.write c.ptr
    (ServicePlatformInvokeOrigin.saved c)
  exact ⟨y,m,live,r,t.body,t.live,t.keeps,t.slots,t.ret,t.ordered,t.words,
    protect c fun a sep => (ServicePlatformInvokeKeep.off t.keeps a sep).2⟩

theorem run_add (k l pc : Nat) (x : XSt) (m : Bytes) :
    run (k+l) pc x m = (run k pc x m).bind (fun (q,y,b) => run l q y b) := by
  exact ServicePlatformInvokeBody.run_add k l pc x m

/-- All 61 cuts, including the pending RET. The suffix uses the *same*
final state, not another choice of paired wrapper or a fresh input. -/
theorem cut (c : Called ram x scratch gf retire p o e w q d v out z)
    (r : Trace p x v z y m) (k : Nat) (le : k ≤ 60) :
    ∃ j u b i, XSteps Invoke.program 0 z j u k ∧
      run k 0x200050 z (memory v) = some (rip j,u,b) ∧ Live u b ∧
      Keeps (memory v) b ∧ ProtectedState x v b ∧ fetchX Invoke.program j = some i ∧
      fetch (rip j) u b = some (withRel (relAt Invoke.program j.toNat i) i,blen i,b) ∧
      (k < 60 → i ≠ .ret) ∧ run (60-k) (rip j) u b = some (rip Guest.Low.Wrapper.exitPC,y,m) := by
  obtain ⟨j,u,b,i,path,run₁,h,keep,tail⟩ :=
    ServicePlatformInvokeBody.cut c.entry r.outcome.run r.start r.body k le
  exact ⟨j,u,b,i,path,run₁,h,keep,protect c (fun a sep =>
    (ServicePlatformInvokeKeep.off keep a sep).1),tail⟩

#print axioms protect
#print axioms trace
#print axioms run_add
#print axioms cut
end FormLang.Architecture.ServicePlatformInvokeTrace
