import FormLang.Architecture.ServicePlatformRejoin
import FormLang.Architecture.ServicePlatformPeerMerge
import FormLang.Architecture.ServicePlatformBackDma

/-! Retain checked replies through A's saved continuation and four fetch walks.
The final device batch still precedes the first job gate. -/
namespace FormLang.Architecture.ServicePlatformRejoinDma
open Backend.X64 Backend.X64ShippedAccept BootByteWalk Hardware
open Sys.KBootPages (Tenant)
open Sys.X86Trap (St)
open ServicePlatformRun (Started)
open ServicePlatformFirstResume (Output)
open ServicePlatformIntRun (Event)
open ServicePlatformRejoinPaid renaming post → afterFetch
open ServicePlatformDma (Batch Schedule roots requests merge)
open ServicePlatformInitBytes (byte)

def execute (ram : Bytes) (scratch : St) (gf : Nat → Nat) (s : Schedule) (last : Batch)
    (t : Tenant) : Option (Output × (Guest.Shim.Op × Nat × Bytes) × List ServiceDma.Reply) := do
  let (v,rs) ← ServicePlatformBackDma.execute ram scratch gf s last t
  let out ← ServicePlatformPeerResume.runAt false v scratch
  let inst ← ServicePlatformRejoinFetch.fetch out
  return (out,inst,rs)

variable {initial ram : Bytes} {x : XSt} {B k : Nat} {lsr : Nat → Nat}
  {mode : ServiceModeSwitch.Input} {scratch : St} {gf : Nat → Nat}
  {retire : BootInterrupt.Hook} {p : ServiceRun.Pair staged B lsr}

theorem first (h : ServicePlatform.Handoff initial ram)
    (start : Started ram mode scratch gf retire p x k) (s : Schedule) (last : Batch) (t : Tenant)
    (len : s.length = k+49) :
    let dev := ServiceDma.run (requests last s) ram
    ∃ o e w q d v out v' z, ServicePlatformDma.Entry ram x scratch gf retire p s last t o ∧
      ServicePlatformRejoin.Resumed ram x scratch gf retire p o e w q d v out ∧
      execute ram scratch gf s last t = some (out,(.load 7 0,4,afterFetch (byte v)),dev.2) ∧
      ServicePlatformRejoin.execute ram scratch gf (roots s) t = some z ∧
      ServicePlatformRejoin.instruction ram scratch gf (roots s) t = some (.load 7 0,4,afterFetch (byte v')) ∧
      out.ram = merge z.ram dev.1 ∧ afterFetch (byte v) = merge (afterFetch (byte v')) dev.1 := by
  obtain ⟨o,e,w,q,d,v,b,entry,sel,run,idle,same⟩ := ServicePlatformBackDma.first h start s last t len
  obtain ⟨out,r⟩ := ServicePlatformRejoin.resume h sel
  obtain ⟨_,_,_,_,_,v',z,_,other,quiet,done,read⟩ := ServicePlatformRejoin.first h start (roots s) t
    ((ServicePlatformDma.roots_length s).trans len)
  have eq := Option.some.inj (idle.symm.trans other)
  subst b
  refine ⟨o,e,w,q,d,v,out,v',z,entry,r,?_,done,read,?_,?_⟩
  · simp only [execute,run,Option.bind_eq_bind,Option.bind_some,r.returned.execute,r.fetch,pure]
  · rw [r.returned.bytes,quiet.returned.bytes,same,ServicePlatformPeerMerge.resume_at false]
  · rw [afterFetch,same,ServicePlatformPeerMerge.resume_at false,ServicePlatformPeerMerge.rejoin .a]; rfl

theorem exact_length (h : ServicePlatform.Handoff initial ram)
    (start : Started ram mode scratch gf retire p x k) (s : Schedule) (last : Batch) (t : Tenant) :
    (execute ram scratch gf s last t).isSome ↔ s.length = k+49 := by
  constructor
  · intro ok
    apply (ServicePlatformBackDma.exact_length h start s last t).mp
    cases eq : ServicePlatformBackDma.execute ram scratch gf s last t with
    | none => simp [execute,eq] at ok
    | some => rfl
  · intro len
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,run,_⟩ := first h start s last t len
    exact Option.isSome_iff_exists.mpr ⟨_,run⟩

open ServicePlatformDma in
theorem witness (initial : Bytes) (scratch : St) (gf : Nat → Nat) :
    let ram := (ServiceDma.run Example.pre (ServiceLoader.load staged initial)).1
    ram 0x800000 = 0 ∧
    ∃ (p : ServiceRun.Pair staged 1 (fun _ => 0x20)) (x : XSt) (k : Nat)
      (o : Output) (e : Event) (w : XSt) (q : Output) (d : Event) (v : XSt) (out : Output),
      Started ram ServiceModeSwitch.exampleInput scratch gf ServiceResume.silent p x k ∧
      k+49 ≤ 878 ∧ ServicePlatformRejoin.Resumed ram x scratch gf ServiceResume.silent p o e w q d v out ∧
      execute ram scratch gf (Example.busy (k+48)) Example.last .b =
        some (out,(.load 7 0,4,afterFetch (byte v)),Example.transcript (k+48)) ∧
      afterFetch (byte v) 0x800000 = 0xa5 := by
  let ram := (ServiceDma.run Example.pre (ServiceLoader.load staged initial)).1
  have h : ServicePlatform.Handoff initial ram := ⟨Example.pre,rfl⟩
  obtain ⟨zero,p,x,k,_,start,bound,_⟩ := ServicePlatformDma.witness initial scratch gf
  obtain ⟨o,e,w,q,d,v,out,_,_,_,r,run,_,_,_,same⟩ := first h start (Example.busy (k+48)) Example.last .b
    (by simp [Example.busy])
  obtain ⟨value,replies⟩ := Example.observed ram (k+48)
  refine ⟨zero,p,x,k,o,e,w,q,d,v,out,start,bound,r,?_,?_⟩
  · rw [run,replies]
  · rw [same,outside _ _ _ (by unfold ServicePlatform.reserved; decide),value]

#print axioms first
#print axioms exact_length
#print axioms witness
end FormLang.Architecture.ServicePlatformRejoinDma
