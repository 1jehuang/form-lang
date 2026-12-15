import FormLang.Architecture.ServicePlatformIntDelivery
import FormLang.Architecture.ServicePlatformIntObserve
import FormLang.Architecture.ServicePlatformIntQuota

/-! Paired launch through the first software interrupt. Hardware gate and
TR availability, the initial IDT stores, legal data accesses, and absence
of interference after the outer RET remain model conditions. The byte
execution ends before CLD. The later pair is the existing projected run:
we compare its observations, not its whole machine, to the live event. -/
namespace FormLang.Architecture.ServicePlatformInt
open Backend.X64 Backend.X64ShippedAccept BootByteWalk
open Sys.X86Trap (St)
open Sys.KBootPages (Tenant)
open ServicePlatformRun (Started)
open ServicePlatformFirstResume (Output)
open ServicePlatformFirstEntry (Returned Joined)
open ServicePlatformFirst (afterFetch)
open ServicePlatformIntRun (Event)
open ServicePlatformIntDelivery (event Normal)
open ServicePlatformSnapshot (image)

variable {B k : Nat} {lsr : Nat → Nat} {mode : ServiceModeSwitch.Input} {gf : Nat → Nat}
  {retire : BootInterrupt.Hook} {p : ServiceRun.Pair staged B lsr}
  {initial ram b : Bytes} {x : XSt} {scratch : St} {ts : List Tenant} {t : Tenant} {o : Output}

/-- Bind the comparison to the exact interrupt witness consumed by the
original yield and continuation, not an independently chosen handler. -/
def Agrees (p : ServiceRun.Pair staged B lsr) (code : ByteArray) (x : XSt) (scratch : St)
    (gf : Nat → Nat) (retire : BootInterrupt.Hook) (o : Output) (e : Event) :=
  ∃ irq handled dispatched v x' y' z' w r,
    BootIDT.invoke code 128 true (ServiceExitGate.supervisor (BootExitContext.kernel staged false) x)
      false (ServiceStart.afterInt o.user) gf = some irq ∧
    ServicePlatformIntObserve.Match (e.kernel o.cpu) irq ∧
    ServiceLoaderTrace.Yield staged false x o.user gf retire irq handled dispatched code ∧
    ServiceLoaderTrace.Continuation p scratch gf retire code dispatched v x' y' z' w r

structure Delivered (ram : Bytes) (x : XSt) (scratch : St) (gf : Nat → Nat)
    (retire : BootInterrupt.Hook) (p : ServiceRun.Pair staged B lsr) (o : Output) (e : Event) : Prop where
  live : ServicePlatformIntLive.Live ram o (afterFetch o.ram)
  run : ServicePlatformIntRun.run o gf = some e
  normal : Normal o gf (afterFetch o.ram) e
  bytes : e.ram = ServicePlatformIntFrame.saved (afterFetch o.ram) o.user
  outside : ∀ a, a < 0x10cfc8 ∨ 0x10d000 ≤ a → e.ram a = afterFetch o.ram a
  tables : ServicePlatformUserTables.Tables e.ram
  quota : ∀ a, ServiceLoaderTrace.QuotaKey a → a%8 = 0 → word e.ram a = x.m.mem a
  held : ∀ i, Sys.KBootQuota.Held (ServicePlatformIntQuota.view e.ram) i 1 false
  agree : ∀ pad, Agrees p (image ram pad) x scratch gf retire o e

private theorem agrees {e : Event} {code : ByteArray} (cert : PairedImage.accept code = true)
    (ret : Returned t x b scratch o) (norm : Normal o gf (afterFetch o.ram) e)
    (joined : Joined p code x scratch gf retire o) : Agrees p code x scratch gf retire o e := by
  obtain ⟨irq,y,z,v,x',y',z',w,r,inv,path,tail⟩ := joined
  have actual := ServicePlatformIntDelivery.invoke cert ret gf (afterFetch o.ram)
  have agree := ServicePlatformIntObserve.compare (w := e.kernel o.cpu) ret.first ret.top cert
    norm.regs norm.df norm.aligned inv actual
  exact ⟨irq,y,z,v,x',y',z',w,r,inv,agree,path,tail⟩

/-- Only reserved bytes need agree at the outer RET. This same lemma
handles both the quiet startup and permitted interleaved device batches. -/
theorem deliver (h : ServicePlatform.Handoff initial ram)
    (start : Started ram mode scratch gf retire p x k) (len : ts.length = k+49)
    (ret : Returned t x b scratch o)
    (same : ∀ a, ServicePlatform.reserved a → b a = ServicePlatformUserSeed.backing ram
      (ServicePlatformStepMarks.marks ts (ServicePlatformInitBytes.byte x)) a)
    (tab : ServicePlatformUserTables.Tables o.ram)
    (joined : ∀ pad, Joined p (image ram pad) x scratch gf retire o) :
    ∃ e, Delivered ram x scratch gf retire p o e := by
  have l := ServicePlatformIntLive.live h (start.connected h).1.returned.frame ret same tab
  have run := ServicePlatformIntDelivery.execute h ret l gf
  have norm := ServicePlatformIntDelivery.normalized ret l gf
  have paid := ServicePlatformIntQuota.held h start len ret same
  have off := ServicePlatformIntFrame.off (afterFetch o.ram) ret.top
  have tables := ServicePlatformIntFrame.tables l.tables ret.top
  exact ⟨event o gf (afterFetch o.ram),l,run,norm,rfl,off,tables,paid.1,paid.2,
    fun pad => agrees (ServicePlatformSnapshot.admitted h pad).1 ret norm (joined pad)⟩

/-- One computation from the installed snapshot through the common label. -/
def execute (ram : Bytes) (scratch : St) (gf : Nat → Nat) (ts : List Tenant) (t : Tenant) :=
  (ServicePlatformFirst.execute ram scratch ts t).bind fun o => ServicePlatformIntRun.run o gf

theorem first (h : ServicePlatform.Handoff initial ram)
    (start : Started ram mode scratch gf retire p x k) (ts : List Tenant) (t : Tenant)
    (len : ts.length = k+49) :
    ∃ o e, ServicePlatformFirst.Entry ram x scratch gf retire p ts t o ∧
      Delivered ram x scratch gf retire p o e ∧ execute ram scratch gf ts t = some e := by
  obtain ⟨o,entry⟩ := ServicePlatformFirst.first h start ts t len
  have ⟨_,ret,tab,_,_,_,joined⟩ := entry
  obtain ⟨e,d⟩ := deliver h start len ret (fun _ _ => rfl) tab joined
  exact ⟨o,e,entry,d,by rw [execute,entry.1,Option.bind_some,d.run]⟩

/-- Neither missing startup instructions nor extra roots are tolerated. -/
theorem exact_length (h : ServicePlatform.Handoff initial ram)
    (start : Started ram mode scratch gf retire p x k) (ts : List Tenant) (t : Tenant) :
    (execute ram scratch gf ts t).isSome ↔ ts.length = k+49 := by
  constructor
  · intro ok
    apply (ServicePlatformFirst.exact_length h start ts t).mp
    unfold execute at ok
    cases eq : ServicePlatformFirst.execute ram scratch ts t with
    | none => simp [eq] at ok
    | some => rfl
  · intro len
    obtain ⟨_,e,_,_,run⟩ := first h start ts t len
    exact Option.isSome_iff_exists.mpr ⟨e,run⟩

#print axioms deliver
#print axioms first
#print axioms exact_length
end FormLang.Architecture.ServicePlatformInt
