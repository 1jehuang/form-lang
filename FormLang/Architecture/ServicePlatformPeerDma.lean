import FormLang.Architecture.ServicePlatformPeer
import FormLang.Architecture.ServicePlatformPeerMerge
import FormLang.Architecture.ServicePlatformYieldDma

/-! Retain checked replies through B's live restore and two fetch walks.
The final device batch still precedes the first job gate. -/
namespace FormLang.Architecture.ServicePlatformPeerDma
open Backend.X64 Backend.X64ShippedAccept BootByteWalk Hardware
open Sys.KBootPages (Tenant)
open Sys.X86Trap (St)
open ServicePlatformRun (Started)
open ServicePlatformFirstResume (Output)
open ServicePlatformIntRun (Event)
open ServicePlatformPeerPaid renaming post → afterFetch
open ServicePlatformDma (Batch Schedule roots requests merge)
open ServicePlatformInitBytes (byte)

def execute (ram : Bytes) (scratch : St) (gf : Nat → Nat) (s : Schedule) (last : Batch)
    (t : Tenant) : Option (Output × (Guest.Shim.Op × Nat × Bytes) × List ServiceDma.Reply) := do
  let (w,rs) ← ServicePlatformYieldDma.execute ram scratch gf s last t
  let q ← ServicePlatformPeerResume.run w scratch
  let inst ← ServicePlatformUserFetch.fetch q
  return (q,inst,rs)

variable {initial ram : Bytes} {x : XSt} {B k : Nat} {lsr : Nat → Nat}
  {mode : ServiceModeSwitch.Input} {scratch : St} {gf : Nat → Nat}
  {retire : BootInterrupt.Hook} {p : ServiceRun.Pair staged B lsr}

theorem first (h : ServicePlatform.Handoff initial ram)
    (start : Started ram mode scratch gf retire p x k) (s : Schedule) (last : Batch) (t : Tenant)
    (len : s.length = k+49) :
    let dev := ServiceDma.run (requests last s) ram
    ∃ o e w q v z, ServicePlatformDma.Entry ram x scratch gf retire p s last t o ∧
      ServicePlatformPeer.Resumed ram x scratch gf retire p o e w q ∧
      execute ram scratch gf s last t = some (q,(.int 128,2,afterFetch (byte w)),dev.2) ∧
      ServicePlatformPeer.execute ram scratch gf (roots s) t = some z ∧
      ServicePlatformPeer.instruction ram scratch gf (roots s) t = some (.int 128,2,afterFetch (byte v)) ∧
      q.ram = merge z.ram dev.1 ∧ afterFetch (byte w) = merge (afterFetch (byte v)) dev.1 := by
  obtain ⟨o,e,w,v,entry,sel,run,idle,same⟩ := ServicePlatformYieldDma.first h start s last t len
  obtain ⟨q,r⟩ := ServicePlatformPeer.resume h start (ts := roots s) entry.restore
    (ServicePlatformDma.inside _ _) sel
  obtain ⟨_,_,u,z,_,other,quiet,done,read⟩ := ServicePlatformPeer.first h start (roots s) t
    ((ServicePlatformDma.roots_length s).trans len)
  have eq := Option.some.inj (idle.symm.trans other)
  subst u
  refine ⟨o,e,w,q,v,z,entry,r,?_,done,read,?_,?_⟩
  · simp only [execute,run,Option.bind_eq_bind,Option.bind_some,r.returned.execute,r.fetch,pure]
  · rw [r.returned.bytes,quiet.returned.bytes,same,ServicePlatformPeerMerge.resume]
  · rw [afterFetch,same,ServicePlatformPeerMerge.resume,ServicePlatformPeerMerge.fetch]; rfl

theorem exact_length (h : ServicePlatform.Handoff initial ram)
    (start : Started ram mode scratch gf retire p x k) (s : Schedule) (last : Batch) (t : Tenant) :
    (execute ram scratch gf s last t).isSome ↔ s.length = k+49 := by
  constructor
  · intro ok
    apply (ServicePlatformYieldDma.exact_length h start s last t).mp
    cases eq : ServicePlatformYieldDma.execute ram scratch gf s last t with
    | none => simp [execute,eq] at ok
    | some => rfl
  · intro len
    obtain ⟨_,_,_,_,_,_,_,_,run,_⟩ := first h start s last t len
    exact Option.isSome_iff_exists.mpr ⟨_,run⟩

open ServicePlatformDma in
theorem witness (initial : Bytes) (scratch : St) (gf : Nat → Nat) :
    let ram := (ServiceDma.run Example.pre (ServiceLoader.load staged initial)).1
    ram 0x800000 = 0 ∧
    ∃ (p : ServiceRun.Pair staged 1 (fun _ => 0x20)) (x : XSt) (k : Nat)
      (o : Output) (e : Event) (w : XSt) (q : Output),
      Started ram ServiceModeSwitch.exampleInput scratch gf ServiceResume.silent p x k ∧
      k+49 ≤ 878 ∧ ServicePlatformPeer.Resumed ram x scratch gf ServiceResume.silent p o e w q ∧
      execute ram scratch gf (Example.busy (k+48)) Example.last .b =
        some (q,(.int 128,2,afterFetch (byte w)),Example.transcript (k+48)) ∧
      afterFetch (byte w) 0x800000 = 0xa5 := by
  let ram := (ServiceDma.run Example.pre (ServiceLoader.load staged initial)).1
  have h : ServicePlatform.Handoff initial ram := ⟨Example.pre,rfl⟩
  obtain ⟨zero,p,x,k,_,start,bound,_⟩ := ServicePlatformDma.witness initial scratch gf
  obtain ⟨o,e,w,q,_,_,_,r,run,_,_,_,same⟩ := first h start (Example.busy (k+48)) Example.last .b
    (by simp [Example.busy])
  obtain ⟨value,replies⟩ := Example.observed ram (k+48)
  refine ⟨zero,p,x,k,o,e,w,q,start,bound,r,?_,?_⟩
  · rw [run,replies]
  · rw [same,outside _ _ _ (by unfold ServicePlatform.reserved; decide),value]

#print axioms first
#print axioms exact_length
#print axioms witness
end FormLang.Architecture.ServicePlatformPeerDma
