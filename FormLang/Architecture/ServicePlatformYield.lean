import FormLang.Architecture.ServicePlatformYieldAgreement

/-! First user yield through selection of B in the paired projection. Use the
same delivered event and the same startup ledger, including on device runs.
The continuation is a comparison with the earlier word projection, not a
claim that B has executed an instruction or a fresh-walk IRET from this RAM. -/
namespace FormLang.Architecture.ServicePlatformYield
open Backend.X64 Backend.X64ShippedAccept BootByteWalk
open Sys.KBootPages (Tenant)
open Sys.X86Trap (St)
open ServicePlatformRun (Started)
open ServicePlatformFirstResume (Output)
open ServicePlatformIntRun (Event)
open ServicePlatformInt (Delivered)
open ServicePlatformInitBytes (byte)
open ServicePlatformYieldDispatch (Dispatched)
open ServicePlatformYieldAgreement (Agrees)

variable {initial ram b : Bytes} {x : XSt} {mode : ServiceModeSwitch.Input}
  {B k : Nat} {lsr gf : Nat → Nat} {retire : BootInterrupt.Hook}
  {scratch : St} {p : ServiceRun.Pair staged B lsr}
  {ts : List Tenant} {t : Tenant} {o : Output} {e : Event}

/-- Continue the actual first restore. Do not reconstruct the guest or the IRQ
frame from a second reference machine. -/
def advance (o : Output) (gf : Nat → Nat) : Option XSt := do
  let e ← ServicePlatformIntRun.run o gf
  ServicePlatformYieldDispatch.run o e

def execute (ram : Bytes) (scratch : St) (gf : Nat → Nat) (ts : List Tenant) (t : Tenant) :=
  (ServicePlatformFirst.execute ram scratch ts t).bind fun o => advance o gf

structure Selected (ram : Bytes) (x : XSt) (scratch : St) (gf : Nat → Nat)
    (retire : BootInterrupt.Hook) (p : ServiceRun.Pair staged B lsr)
    (o : Output) (e : Event) (w : XSt) : Prop where
  delivered : Delivered ram x scratch gf retire p o e
  initial : ServiceStart.Initial false o.user
  root : word e.ram 0x109008 = 0x103000
  text : ServicePlatformYieldText.Text e.ram
  live : Dispatched o e w
  result : advance o gf = some w
  quota : ∀ a, ServiceLoaderTrace.QuotaKey a → a%8 = 0 → word (byte w) a = x.m.mem a
  held : ∀ i, Sys.KBootQuota.Held (ServicePlatformIntQuota.view (byte w)) i 1 false
  agree : ∀ pad, Agrees p (ServicePlatformSnapshot.image ram pad) x scratch gf retire o e w

theorem select (h : ServicePlatform.Handoff initial ram)
    (start : Started ram mode scratch gf retire p x k)
    (ret : ServicePlatformFirstEntry.Returned t x b scratch o)
    (same : ∀ a, ServicePlatform.reserved a → b a = ServicePlatformUserSeed.backing ram
      (ServicePlatformStepMarks.marks ts (byte x)) a)
    (d : Delivered ram x scratch gf retire p o e) :
    ∃ w, Selected ram x scratch gf retire p o e w := by
  have s := ServicePlatformYieldState.state h (start.connected h).1.returned.frame ret same d
  obtain ⟨w,r⟩ := ServicePlatformYieldDispatch.dispatch s
  obtain ⟨words,paid⟩ := ServicePlatformYieldPaid.paid d r.outside
  refine ⟨w,d,ret.first,s.root,s.live.text,r,?_,words,paid,ServicePlatformYieldAgreement.agree d r⟩
  simp only [advance,d.run,Option.bind_eq_bind,Option.bind_some,ServicePlatformYieldDispatch.run,r.executed]

theorem first (h : ServicePlatform.Handoff initial ram)
    (start : Started ram mode scratch gf retire p x k) (ts : List Tenant) (t : Tenant)
    (len : ts.length = k+49) :
    ∃ o e w, ServicePlatformFirst.Entry ram x scratch gf retire p ts t o ∧
      Selected ram x scratch gf retire p o e w ∧ execute ram scratch gf ts t = some w := by
  obtain ⟨o,e,entry,d,_⟩ := ServicePlatformInt.first h start ts t len
  obtain ⟨w,r⟩ := select h start entry.2.1 (ts := ts) (fun _ _ => rfl) d
  exact ⟨o,e,w,entry,r,by rw [execute,entry.1,Option.bind_some,r.result]⟩

theorem exact_length (h : ServicePlatform.Handoff initial ram)
    (start : Started ram mode scratch gf retire p x k) (ts : List Tenant) (t : Tenant) :
    (execute ram scratch gf ts t).isSome ↔ ts.length = k+49 := by
  constructor
  · intro ok
    apply (ServicePlatformFirst.exact_length h start ts t).mp
    cases eq : ServicePlatformFirst.execute ram scratch ts t with
    | none => simp [execute,eq] at ok
    | some => rfl
  · intro len
    obtain ⟨_,_,_,_,_,run⟩ := first h start ts t len
    exact Option.isSome_iff_exists.mpr ⟨_,run⟩

end FormLang.Architecture.ServicePlatformYield
