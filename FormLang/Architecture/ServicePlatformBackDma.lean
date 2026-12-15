import FormLang.Architecture.ServicePlatformPeerDma
import FormLang.Architecture.ServicePlatformBack

/-! Dispatch B's fetched INT with the checked device transcript intact. -/
namespace FormLang.Architecture.ServicePlatformBackDma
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
    (t : Tenant) : Option (XSt × List ServiceDma.Reply) := do
  let (q,(.int v,len,m),rs) ← ServicePlatformPeerDma.execute ram scratch gf s last t | none
  let d ← ServicePlatformIntRun.deliverAt true q gf v len m
  let next ← ServicePlatformYieldDispatch.runAt true q d
  return (next,rs)

variable {initial ram : Bytes} {x : XSt} {B k : Nat} {lsr : Nat → Nat}
  {mode : ServiceModeSwitch.Input} {scratch : St} {gf : Nat → Nat}
  {retire : BootInterrupt.Hook} {p : ServiceRun.Pair staged B lsr}

theorem first (h : ServicePlatform.Handoff initial ram)
    (start : Started ram mode scratch gf retire p x k) (s : Schedule) (last : Batch) (t : Tenant)
    (len : s.length = k+49) :
    let dev := ServiceDma.run (requests last s) ram
    ∃ o e w q d v z, ServicePlatformDma.Entry ram x scratch gf retire p s last t o ∧
      ServicePlatformBack.Selected ram x scratch gf retire p o e w q d v ∧
      execute ram scratch gf s last t = some (v,dev.2) ∧
      ServicePlatformBack.execute ram scratch gf (roots s) t = some z ∧
      byte v = merge (byte z) dev.1 := by
  obtain ⟨o,e,w,q,f,_,entry,r,run,_,read,_,same⟩ := ServicePlatformPeerDma.first h start s last t len
  obtain ⟨d,done⟩ := ServicePlatformSecond.deliver h r
  obtain ⟨v,selected⟩ := ServicePlatformBack.select h done
  obtain ⟨_,_,u,_,_,_,_,peer,other,quiet,_⟩ := ServicePlatformSecond.first h start (roots s) t
    ((ServicePlatformDma.roots_length s).trans len)
  obtain ⟨z,idle⟩ := ServicePlatformBack.select h quiet
  have eq : afterFetch (byte f) = afterFetch (byte u) :=
    congrArg (fun a => a.2.2) (Option.some.inj (read.symm.trans other))
  refine ⟨o,e,w,q,d,v,z,entry,selected,?_,?_,?_⟩
  · simp only [execute,run,Option.bind_eq_bind,Option.bind_some,done.applyGate,selected.live.executed,pure]
  · rw [ServicePlatformBack.execute,peer,Option.bind_some,idle.result]
  · apply ServicePlatformBackMerge.merge done selected.live quiet idle.live
    rw [done.bytes,quiet.bytes,same,eq]
    exact ServicePlatformIntMerge.saved_merge_at true r.returned.first r.returned.top
      quiet.resumed.returned.first quiet.resumed.returned.top _ _

theorem exact_length (h : ServicePlatform.Handoff initial ram)
    (start : Started ram mode scratch gf retire p x k) (s : Schedule) (last : Batch) (t : Tenant) :
    (execute ram scratch gf s last t).isSome ↔ s.length = k+49 := by
  constructor
  · intro ok
    apply (ServicePlatformPeerDma.exact_length h start s last t).mp
    cases eq : ServicePlatformPeerDma.execute ram scratch gf s last t with
    | none => simp [execute,eq] at ok
    | some => rfl
  · intro len
    obtain ⟨_,_,_,_,_,_,_,_,_,run,_⟩ := first h start s last t len
    exact Option.isSome_iff_exists.mpr ⟨_,run⟩

open ServicePlatformDma in
theorem witness (initial : Bytes) (scratch : St) (gf : Nat → Nat) :
    let ram := (ServiceDma.run Example.pre (ServiceLoader.load staged initial)).1
    ram 0x800000 = 0 ∧
    ∃ (p : ServiceRun.Pair staged 1 (fun _ => 0x20)) (x : XSt) (k : Nat)
      (o : Output) (e : Event) (w : XSt) (q : Output) (d : Event) (v : XSt),
      Started ram ServiceModeSwitch.exampleInput scratch gf ServiceResume.silent p x k ∧
      k+49 ≤ 878 ∧ ServicePlatformBack.Selected ram x scratch gf ServiceResume.silent p o e w q d v ∧
      execute ram scratch gf (Example.busy (k+48)) Example.last .b =
        some (v,Example.transcript (k+48)) ∧
      byte v 0x800000 = 0xa5 := by
  let ram := (ServiceDma.run Example.pre (ServiceLoader.load staged initial)).1
  have h : ServicePlatform.Handoff initial ram := ⟨Example.pre,rfl⟩
  obtain ⟨zero,p,x,k,_,start,bound,_⟩ := ServicePlatformDma.witness initial scratch gf
  obtain ⟨o,e,w,q,d,v,_,_,r,run,_,same⟩ := first h start (Example.busy (k+48)) Example.last .b
    (by simp [Example.busy])
  obtain ⟨value,replies⟩ := Example.observed ram (k+48)
  refine ⟨zero,p,x,k,o,e,w,q,d,v,start,bound,r,?_,?_⟩
  · rw [run,replies]
  · rw [same,outside _ _ _ (by unfold ServicePlatform.reserved; decide),value]

#print axioms first
#print axioms exact_length
#print axioms witness
end FormLang.Architecture.ServicePlatformBackDma
