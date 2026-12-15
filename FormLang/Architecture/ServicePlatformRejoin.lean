import FormLang.Architecture.ServicePlatformRejoinEntry
import FormLang.Architecture.ServicePlatformRejoinPaid

/-! Return from B's yield to A's *saved* continuation. The executable
consumes the second dispatcher's output, not a fresh startup image. Four
user translations fetch the shim load at the delayed PC, not its operand. -/
namespace FormLang.Architecture.ServicePlatformRejoin
open Backend.X64 Backend.X64ShippedAccept BootByteWalk
open Sys.KBootPages (Tenant)
open Sys.X86Trap (St)
open ServicePlatformRun (Started)
open ServicePlatformFirstResume (Output)
open ServicePlatformIntRun (Event)
open ServicePlatformInitBytes (byte)
open ServicePlatformRejoinEntry (Returned Joined enter)
open ServicePlatformRejoinPaid renaming post → afterFetch

variable {initial ram : Bytes} {x w v : XSt} {mode : ServiceModeSwitch.Input}
  {B k : Nat} {lsr gf : Nat → Nat} {retire : BootInterrupt.Hook}
  {scratch : St} {p : ServiceRun.Pair staged B lsr}
  {o q : Output} {e d : Event}

def execute (ram : Bytes) (scratch : St) (gf : Nat → Nat) (ts : List Tenant) (t : Tenant) :=
  (ServicePlatformBack.execute ram scratch gf ts t).bind fun v =>
    ServicePlatformPeerResume.runAt false v scratch

def instruction (ram : Bytes) (scratch : St) (gf : Nat → Nat) (ts : List Tenant) (t : Tenant) :=
  (execute ram scratch gf ts t).bind ServicePlatformRejoinFetch.fetch

structure Resumed (ram : Bytes) (x : XSt) (scratch : St) (gf : Nat → Nat)
    (retire : BootInterrupt.Hook) (p : ServiceRun.Pair staged B lsr)
    (o : Output) (e : Event) (w : XSt) (q : Output) (d : Event) (v : XSt) (out : Output) : Prop where
  selected : ServicePlatformBack.Selected ram x scratch gf retire p o e w q d v
  returned : Returned v scratch out
  fetch : ServicePlatformRejoinFetch.fetch out = some (.load 7 0,4,afterFetch (byte v))
  tables : ServicePlatformUserTables.Tables (afterFetch (byte v))
  quota : ∀ a, ServiceLoaderTrace.QuotaKey a → a%8 = 0 → word (afterFetch (byte v)) a = x.m.mem a
  held : ∀ i, Sys.KBootQuota.Held (ServicePlatformIntQuota.view (afterFetch (byte v))) i 1 false
  saved : ∀ i j, j < 22 → word (afterFetch (byte v)) (BootInterrupt.frame i+8*j) =
    word (byte v) (BootInterrupt.frame i+8*j)
  joined : ∀ pad, Joined p (ServicePlatformSnapshot.image ram pad) x scratch gf retire o e w q d v out

/-- The same output works with every admissible padding of the paired image. -/
theorem resume (h : ServicePlatform.Handoff initial ram)
    (s : ServicePlatformBack.Selected ram x scratch gf retire p o e w q d v) :
    ∃ out, Resumed ram x scratch gf retire p o e w q d v out := by
  obtain ⟨out,r,_⟩ := enter h s ram
  obtain ⟨read,tables⟩ := ServicePlatformRejoinFetch.instruction (o := out) .a r.switched.root
    r.fields.user r.pc r.shim r.tables
  obtain ⟨words,held⟩ := ServicePlatformRejoinPaid.paid (x := x) s.quota s.held
  refine ⟨out,s,r,?_,?_,words,held,ServicePlatformRejoinPaid.saved _,fun pad => ?_⟩
  · rw [afterFetch,← r.bytes]; exact read
  · rw [afterFetch,← r.bytes]; exact tables
  · obtain ⟨other,r',joined⟩ := enter h s pad
    exact Option.some.inj (r'.execute.symm.trans r.execute) ▸ joined

theorem first (h : ServicePlatform.Handoff initial ram)
    (start : Started ram mode scratch gf retire p x k) (ts : List Tenant) (t : Tenant)
    (len : ts.length = k+49) :
    ∃ o e w q d v out, ServicePlatformFirst.Entry ram x scratch gf retire p ts t o ∧
      ServicePlatformBack.execute ram scratch gf ts t = some v ∧
      Resumed ram x scratch gf retire p o e w q d v out ∧ execute ram scratch gf ts t = some out ∧
      instruction ram scratch gf ts t = some (.load 7 0,4,afterFetch (byte v)) := by
  obtain ⟨o,e,w,q,d,v,entry,_,s,run⟩ := ServicePlatformBack.first h start ts t len
  obtain ⟨out,r⟩ := resume h s
  have done : execute ram scratch gf ts t = some out := by
    rw [execute,run,Option.bind_some,r.returned.execute]
  exact ⟨o,e,w,q,d,v,out,entry,run,r,done,by rw [instruction,done,Option.bind_some,r.fetch]⟩

theorem exact_length (h : ServicePlatform.Handoff initial ram)
    (start : Started ram mode scratch gf retire p x k) (ts : List Tenant) (t : Tenant) :
    (instruction ram scratch gf ts t).isSome ↔ ts.length = k+49 := by
  constructor
  · intro ok
    apply (ServicePlatformBack.exact_length h start ts t).mp
    cases eq : ServicePlatformBack.execute ram scratch gf ts t with
    | none => simp [instruction,execute,eq] at ok
    | some => rfl
  · intro len
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,read⟩ := first h start ts t len
    exact Option.isSome_iff_exists.mpr ⟨_,read⟩

#print axioms resume
#print axioms first
#print axioms exact_length
end FormLang.Architecture.ServicePlatformRejoin
