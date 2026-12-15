import FormLang.Architecture.ServicePlatformBackAgreement
import FormLang.Architecture.ServicePlatformBackMerge
import FormLang.Architecture.ServicePlatformBackData

/-! Carry B's live gate through the same save, CALL, warm dispatch and
reload/TEST as A. The selected record is the one A published before B ran.
The endpoint is before the return switch, not an IRET or a timing claim. -/
namespace FormLang.Architecture.ServicePlatformBack
open Backend.X64 Backend.X64ShippedAccept BootByteWalk
open Sys.KBootPages (Tenant)
open Sys.X86Trap (St)
open ServicePlatformRun (Started)
open ServicePlatformFirstResume (Output)
open ServicePlatformIntRun (Event)
open ServicePlatformInitBytes (byte)
open ServicePlatformPeerPaid renaming post → afterFetch
open ServicePlatformSnapshot (image)

variable {initial ram : Bytes} {x w : XSt} {mode : ServiceModeSwitch.Input}
  {B k : Nat} {lsr gf : Nat → Nat} {retire : BootInterrupt.Hook} {scratch : St}
  {p : ServiceRun.Pair staged B lsr} {o q : Output} {e d : Event}

theorem state (h : ServicePlatform.Handoff initial ram)
    (r : ServicePlatformSecond.Delivered ram x scratch gf retire p o e w q d) :
    ServicePlatformYieldState.State q d true := by
  obtain ⟨text,root,other,peer⟩ := ServicePlatformBackData.data h r r.resumed.selected.text
  have input := ServicePlatformYieldView.input_at true r.resumed.returned.first
    r.resumed.returned.switched.root r.normal
  have before : ServicePlatformYieldWalk.Ready (afterFetch (byte w)) .b :=
    ⟨r.live.tables,r.live.marked⟩
  have ready : ServicePlatformYieldWalk.Ready d.ram .b := before.peer fun a ha =>
    r.outside a (by omega)
  exact ⟨input,⟨text,ready⟩,root,other,peer⟩

def advance (q : Output) (gf : Nat → Nat) : Option XSt := do
  let d ← ServicePlatformIntRun.runAt true q gf
  ServicePlatformYieldDispatch.runAt true q d

def execute (ram : Bytes) (scratch : St) (gf : Nat → Nat) (ts : List Tenant) (t : Tenant) :=
  (ServicePlatformPeer.execute ram scratch gf ts t).bind fun q => advance q gf

structure Selected (ram : Bytes) (x : XSt) (scratch : St) (gf : Nat → Nat)
    (retire : BootInterrupt.Hook) (p : ServiceRun.Pair staged B lsr)
    (o : Output) (e : Event) (w : XSt) (q : Output) (d : Event) (v : XSt) : Prop where
  delivered : ServicePlatformSecond.Delivered ram x scratch gf retire p o e w q d
  text : ServicePlatformYieldText.Text d.ram
  live : ServicePlatformYieldDispatch.Dispatched q d v true
  result : advance q gf = some v
  quota : ∀ a, ServiceLoaderTrace.QuotaKey a → a%8 = 0 → word (byte v) a = x.m.mem a
  held : ∀ i, Sys.KBootQuota.Held (ServicePlatformIntQuota.view (byte v)) i 1 false
  saved : ∀ j, j < 22 → word (byte v) (0x10cf50+8*j) = word (byte w) (0x10cf50+8*j)
  agree : ∀ pad, ServicePlatformBackAgreement.Agrees p (image ram pad) x scratch gf retire o e w q d v

theorem select (h : ServicePlatform.Handoff initial ram)
    (r : ServicePlatformSecond.Delivered ram x scratch gf retire p o e w q d) :
    ∃ v, Selected ram x scratch gf retire p o e w q d v := by
  have source := state h r
  obtain ⟨v,s⟩ := ServicePlatformYieldDispatch.dispatch_at source
  have paid := ServicePlatformYieldPaid.paid_at true (x := x) r.quota r.held s.untouched
  have saved := ServicePlatformBackMerge.saved r s
  refine ⟨v,r,source.live.text,s,?_,paid.1,paid.2,saved,ServicePlatformBackAgreement.agree r s saved⟩
  simp only [advance,r.run,Option.bind_eq_bind,Option.bind_some,s.executed]

theorem first (h : ServicePlatform.Handoff initial ram)
    (start : Started ram mode scratch gf retire p x k) (ts : List Tenant) (t : Tenant)
    (len : ts.length = k+49) :
    ∃ o e w q d v, ServicePlatformFirst.Entry ram x scratch gf retire p ts t o ∧
      ServicePlatformSecond.execute ram scratch gf ts t = some d ∧
      Selected ram x scratch gf retire p o e w q d v ∧ execute ram scratch gf ts t = some v := by
  obtain ⟨o,e,w,q,d,entry,_,ret,_,r,gate⟩ := ServicePlatformSecond.first h start ts t len
  obtain ⟨v,s⟩ := select h r
  exact ⟨o,e,w,q,d,v,entry,gate,s,by rw [execute,ret,Option.bind_some,s.result]⟩

theorem exact_length (h : ServicePlatform.Handoff initial ram)
    (start : Started ram mode scratch gf retire p x k) (ts : List Tenant) (t : Tenant) :
    (execute ram scratch gf ts t).isSome ↔ ts.length = k+49 := by
  constructor
  · intro ok
    apply (ServicePlatformYield.exact_length h start ts t).mp
    cases eq : ServicePlatformYield.execute ram scratch gf ts t with
    | none => simp [execute,ServicePlatformPeer.execute,eq] at ok
    | some => rfl
  · intro len
    obtain ⟨_,_,_,_,_,_,_,_,_,run⟩ := first h start ts t len
    exact Option.isSome_iff_exists.mpr ⟨_,run⟩

#print axioms state
#print axioms select
#print axioms first
#print axioms exact_length
end FormLang.Architecture.ServicePlatformBack
