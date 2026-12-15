import FormLang.Architecture.ServicePlatformPeerEntry
import FormLang.Architecture.ServicePlatformPeerPaid

/-! The first A-to-B handoff. The dispatcher's own byte image feeds B's
restore, then two fresh user walks under B fetch the next INT. The latter
is decoded, not executed here. The gate in Joined is a separate projection. -/
namespace FormLang.Architecture.ServicePlatformPeer
open Backend.X64 Backend.X64ShippedAccept BootByteWalk
open Sys.KBootPages (Tenant)
open Sys.X86Trap (St)
open ServicePlatformRun (Started)
open ServicePlatformFirstResume (Output)
open ServicePlatformIntRun (Event)
open ServicePlatformInitBytes (byte)
open ServicePlatformPeerEntry (Returned Joined enter)
open ServicePlatformPeerPaid renaming post → afterFetch

variable {initial ram b : Bytes} {x w : XSt} {mode : ServiceModeSwitch.Input}
  {B k : Nat} {lsr gf : Nat → Nat} {retire : BootInterrupt.Hook}
  {scratch : St} {p : ServiceRun.Pair staged B lsr}
  {ts : List Tenant} {t : Tenant} {o : Output} {e : Event}

def execute (ram : Bytes) (scratch : St) (gf : Nat → Nat) (ts : List Tenant) (t : Tenant) :=
  (ServicePlatformYield.execute ram scratch gf ts t).bind fun w =>
    ServicePlatformPeerResume.run w scratch

def instruction (ram : Bytes) (scratch : St) (gf : Nat → Nat) (ts : List Tenant) (t : Tenant) :=
  (execute ram scratch gf ts t).bind ServicePlatformUserFetch.fetch

structure Resumed (ram : Bytes) (x : XSt) (scratch : St) (gf : Nat → Nat)
    (retire : BootInterrupt.Hook) (p : ServiceRun.Pair staged B lsr)
    (o : Output) (e : Event) (w : XSt) (q : Output) : Prop where
  selected : ServicePlatformYield.Selected ram x scratch gf retire p o e w
  setup : ServicePlatformPeerSetup.Setup ram w
  returned : Returned w scratch q
  fetch : ServicePlatformUserFetch.fetch q = some (.int 128,2,afterFetch (byte w))
  tables : ServicePlatformUserTables.Tables (afterFetch (byte w))
  quota : ∀ a, ServiceLoaderTrace.QuotaKey a → a%8 = 0 → word (afterFetch (byte w)) a = x.m.mem a
  held : ∀ i, Sys.KBootQuota.Held (ServicePlatformIntQuota.view (afterFetch (byte w))) i 1 false
  saved : ∀ j, j < 22 → word (afterFetch (byte w)) (0x10cf50+8*j) = word (byte w) (0x10cf50+8*j)
  joined : ∀ pad, Joined p (ServicePlatformSnapshot.image ram pad) x scratch gf retire o e w q

/-- Exterior memory may already include checked device stores. Only the
reserved region is needed to join the live return to the paid launch. -/
theorem resume (h : ServicePlatform.Handoff initial ram)
    (start : Started ram mode scratch gf retire p x k)
    (ret : ServicePlatformFirstEntry.Returned t x b scratch o)
    (same : ∀ a, ServicePlatform.reserved a → b a = ServicePlatformUserSeed.backing ram
      (ServicePlatformStepMarks.marks ts (byte x)) a)
    (s : ServicePlatformYield.Selected ram x scratch gf retire p o e w) :
    ∃ q, Resumed ram x scratch gf retire p o e w q := by
  have l := ServicePlatformPeerLive.start h (start.connected h).1.returned.frame ret same s
  have a := ServicePlatformPeerSetup.setup h l s.live
  obtain ⟨q,r,_⟩ := enter h start a s ram
  obtain ⟨read,tables⟩ := ServicePlatformUserFetch.instruction .b r.switched.root
    r.first.user r.first.pc r.shim r.tables
  obtain ⟨words,held⟩ := ServicePlatformPeerPaid.paid s
  refine ⟨q,s,a,r,?_,?_,words,held,ServicePlatformPeerPaid.saved _,fun pad => ?_⟩
  · rw [afterFetch,← r.bytes]; exact read
  · rw [afterFetch,← r.bytes]; exact tables
  · obtain ⟨other,r',joined⟩ := enter h start a s pad
    exact Option.some.inj (r'.execute.symm.trans r.execute) ▸ joined

theorem first (h : ServicePlatform.Handoff initial ram)
    (start : Started ram mode scratch gf retire p x k) (ts : List Tenant) (t : Tenant)
    (len : ts.length = k+49) :
    ∃ o e w q, ServicePlatformFirst.Entry ram x scratch gf retire p ts t o ∧
      ServicePlatformYield.execute ram scratch gf ts t = some w ∧
      Resumed ram x scratch gf retire p o e w q ∧ execute ram scratch gf ts t = some q ∧
      instruction ram scratch gf ts t = some (.int 128,2,afterFetch (byte w)) := by
  obtain ⟨o,e,w,entry,s,run⟩ := ServicePlatformYield.first h start ts t len
  obtain ⟨q,r⟩ := resume h start entry.2.1 (ts := ts) (fun _ _ => rfl) s
  have done : execute ram scratch gf ts t = some q := by
    rw [execute,run,Option.bind_some,r.returned.execute]
  exact ⟨o,e,w,q,entry,run,r,done,by rw [instruction,done,Option.bind_some,r.fetch]⟩

/-- Neither a truncated nor an overlong startup can feed B's first decode. -/
theorem exact_length (h : ServicePlatform.Handoff initial ram)
    (start : Started ram mode scratch gf retire p x k) (ts : List Tenant) (t : Tenant) :
    (instruction ram scratch gf ts t).isSome ↔ ts.length = k+49 := by
  constructor
  · intro ok
    apply (ServicePlatformYield.exact_length h start ts t).mp
    cases eq : ServicePlatformYield.execute ram scratch gf ts t with
    | none => simp [instruction,execute,eq] at ok
    | some => rfl
  · intro len
    obtain ⟨_,_,_,_,_,_,_,_,read⟩ := first h start ts t len
    exact Option.isSome_iff_exists.mpr ⟨_,read⟩

#print axioms resume
#print axioms first
#print axioms exact_length
end FormLang.Architecture.ServicePlatformPeer
