import FormLang.Architecture.ServicePlatformShimTrace
import FormLang.Architecture.ServicePlatformShimPrefix

/-! The same A, B, A continuation now executes the guest caller up to
wrapper entry. The caller uses byte-indexed walks. Entry also supports
an independent warm word projection for the lowered wrapper. -/
namespace FormLang.Architecture.ServicePlatformShim
open Backend.X64 Backend.X64ShippedAccept BootByteWalk
open Sys.KBootPages (Tenant)
open Sys.X86Trap (St)
open ServicePlatformRun (Started)
open ServicePlatformFirstResume (Output)
open ServicePlatformIntRun (Event)
open ServicePlatformInitBytes (byte)
open ServicePlatformShimWarm (user)
open ServicePlatformShimPages (Pages)
open ServicePlatformRejoinPaid renaming post → afterFetch
open ServicePlatformRejoin (Resumed)
open ServicePlatformShimLive renaming post → afterCall
open ServicePlatformShimStep (finish Path)

variable {initial ram : Bytes} {x w v z : XSt} {mode : ServiceModeSwitch.Input}
  {B k : Nat} {lsr gf : Nat → Nat} {retire : BootInterrupt.Hook}
  {scratch : St} {p : ServiceRun.Pair staged B lsr}
  {o q out : Output} {e d : Event}

def execute (ram : Bytes) (scratch : St) (gf : Nat → Nat) (ts : List Tenant) (t : Tenant) := do
  let out ← ServicePlatformRejoin.execute ram scratch gf ts t
  let (op,n,m) ← ServicePlatformRejoinFetch.fetch out
  finish out op n m

/-- Exact byte memory at the wrapper entry, including all walk and stack writes. -/
def memory (v : XSt) := afterCall (afterFetch (byte v))

structure Called (ram : Bytes) (x : XSt) (scratch : St) (gf : Nat → Nat)
    (retire : BootInterrupt.Hook) (p : ServiceRun.Pair staged B lsr)
    (o : Output) (e : Event) (w : XSt) (q : Output) (d : Event) (v : XSt)
    (out : Output) (z : XSt) : Prop where
  resumed : Resumed ram x scratch gf retire p o e w q d v out
  pages : Pages (afterFetch (byte v))
  trace : ServicePlatformShimTrace.Trace out (afterFetch (byte v)) z
  matchWarm : ∃ y, Guest.Shim.Run (ServiceLoader.block out.ram 0x200000 80)
    0x200002 (user out (afterFetch (byte v))) 0x200050 y 12 ∧
    Guest.Shim.Post staged .a (ServiceCertificate.job staged .a) (user out (afterFetch (byte v))) y ∧
    ∀ i, z.r i = y.r i
  entry : Guest.Low.Wrapper.Entry staged .a (ServiceCertificate.job staged .a) z
  body : Guest.Low.Entry staged .a (ServiceCertificate.job staged .a) z
  words : z.m.mem = word (memory v)
  ptr : z.r 12 = Placement.dataVA .a
  ret : z.m.mem (Guest.Shim.slotPA .a) = 0x200039
  write : Guest.Exit.Writable .a z.m
  finalPages : Pages (memory v)
  quota : ∀ a, ServiceLoaderTrace.QuotaKey a → a%8 = 0 → word (memory v) a = x.m.mem a
  held : ∀ i, Sys.KBootQuota.Held (ServicePlatformIntQuota.view (memory v)) i 1 false
  saved : ∀ i j, j < 22 → word (memory v) (BootInterrupt.frame i+8*j) =
    word (byte v) (BootInterrupt.frame i+8*j)

theorem call (r : Resumed ram x scratch gf retire p o e w q d v out)
    (pages : Pages (afterFetch (byte v))) :
    ∃ z, Called ram x scratch gf retire p o e w q d v out z ∧
      finish out (.load 7 0) 4 (afterFetch (byte v)) = some (z,memory v) := by
  let m := afterFetch (byte v)
  have data : ∀ j, j < 259 → word m (Placement.dataPA .a + 8*j) =
      Sys.KBootPages.entry staged (Sys.KBootPages.root .a+4) j := fun j hj => pages .a j (by omega)
  have live := ServicePlatformShimLive.start r pages
  have trace := ServicePlatformShimTrace.execute r pages
  have s := ServicePlatformShimWarm.start r data
  obtain ⟨y,run,warm⟩ := ServicePlatformShimWarm.stage r data
  have gp : (user out m).r GP = 0 := r.returned.fields.regs 15 (by decide)
  obtain ⟨entry,body,regs,words,ptr,ret,wr⟩ := ServicePlatformShimABI.entry live s warm gp
  obtain ⟨quota,paid⟩ := ServicePlatformShimFrame.paid (x := x) r.quota r.held
  refine ⟨_,⟨r,pages,trace,⟨y,run,warm,regs⟩,entry,body,words,ptr,ret,wr,
    ServicePlatformShimFrame.pages pages,quota,paid,?_⟩,trace.finish_eq⟩
  intro i j hj
  exact (ServicePlatformShimFrame.saved m i j hj).trans (r.saved i j hj)

theorem first (h : ServicePlatform.Handoff initial ram)
    (start : Started ram mode scratch gf retire p x k) (ts : List Tenant) (t : Tenant)
    (len : ts.length = k+49) :
    ∃ o e w q d v out z, ServicePlatformFirst.Entry ram x scratch gf retire p ts t o ∧
      Called ram x scratch gf retire p o e w q d v out z ∧
      execute ram scratch gf ts t = some (z,memory v) := by
  obtain ⟨o,e,w,q,d,v,out,f,_,r,done,_⟩ := ServicePlatformRejoin.first h start ts t len
  obtain ⟨z,c,run⟩ := call r (ServicePlatformShimPages.quiet h start f r)
  refine ⟨o,e,w,q,d,v,out,z,f,c,?_⟩
  simp only [execute,done,Option.bind_eq_bind,Option.bind_some,r.fetch,run]

theorem exact_length (h : ServicePlatform.Handoff initial ram)
    (start : Started ram mode scratch gf retire p x k) (ts : List Tenant) (t : Tenant) :
    (execute ram scratch gf ts t).isSome ↔ ts.length = k+49 := by
  constructor
  · intro ok
    apply (ServicePlatformRejoin.exact_length h start ts t).mp
    unfold ServicePlatformRejoin.instruction
    cases eq : ServicePlatformRejoin.execute ram scratch gf ts t with
    | none => simp [execute,eq] at ok
    | some y =>
      cases read : ServicePlatformRejoinFetch.fetch y with
      | none => simp [execute,eq,read] at ok
      | some => simp [read]
  · intro len
    obtain ⟨_,_,_,_,_,_,_,_,_,_,run⟩ := first h start ts t len
    exact Option.isSome_iff_exists.mpr ⟨_,run⟩

#print axioms call
#print axioms first
#print axioms exact_length
end FormLang.Architecture.ServicePlatformShim
