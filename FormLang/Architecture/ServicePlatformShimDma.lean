import FormLang.Architecture.ServicePlatformShim
import FormLang.Architecture.ServicePlatformRejoinDma
import FormLang.Architecture.ServicePlatformShimMerge

/-! Carry the checked DMA transcript through A's physical CALL to wrapper entry. -/
namespace FormLang.Architecture.ServicePlatformShimDma
open Backend.X64 Backend.X64ShippedAccept BootByteWalk Hardware
open Sys.KBootPages (Tenant)
open Sys.X86Trap (St)
open ServicePlatformRun (Started)
open ServicePlatformFirstResume (Output)
open ServicePlatformIntRun (Event)
open ServicePlatformDma (Batch Schedule roots requests merge)
open ServicePlatformShim (Called memory)

def execute (ram : Bytes) (scratch : St) (gf : Nat → Nat) (s : Schedule) (last : Batch)
    (t : Tenant) : Option (XSt × Bytes × List ServiceDma.Reply) := do
  let (out,(op,n,m),rs) ← ServicePlatformRejoinDma.execute ram scratch gf s last t
  let (z,mem) ← ServicePlatformShimStep.finish out op n m
  return (z,mem,rs)

variable {initial ram : Bytes} {x : XSt} {B k : Nat} {lsr : Nat → Nat}
  {mode : ServiceModeSwitch.Input} {scratch : St} {gf : Nat → Nat}
  {retire : BootInterrupt.Hook} {p : ServiceRun.Pair staged B lsr}

theorem first (h : ServicePlatform.Handoff initial ram)
    (start : Started ram mode scratch gf retire p x k) (s : Schedule) (last : Batch) (t : Tenant)
    (len : s.length = k+49) :
    let dev := ServiceDma.run (requests last s) ram
    ∃ o e w q d v out z v' z', ServicePlatformDma.Entry ram x scratch gf retire p s last t o ∧
      Called ram x scratch gf retire p o e w q d v out z ∧
      execute ram scratch gf s last t = some (z,memory v,dev.2) ∧
      ServicePlatformShim.execute ram scratch gf (roots s) t = some (z',memory v') ∧
      memory v = merge (memory v') dev.1 := by
  obtain ⟨o,e,w,q,d,v,out,_,_,entry,r,run,_,read,_,same⟩ :=
    ServicePlatformRejoinDma.first h start s last t len
  obtain ⟨z,c,done⟩ := ServicePlatformShim.call r (ServicePlatformShimPages.device h start entry r)
  obtain ⟨_,_,_,_,_,v',_,f,_,quiet,idle,inst⟩ := ServicePlatformRejoin.first h start (roots s) t
    ((ServicePlatformDma.roots_length s).trans len)
  obtain ⟨z',_,finish⟩ := ServicePlatformShim.call quiet (ServicePlatformShimPages.quiet h start f quiet)
  refine ⟨o,e,w,q,d,v,out,z,v',z',entry,c,?_,?_,?_⟩
  · simp only [execute,run,Option.bind_eq_bind,Option.bind_some,done,pure]
  · simp only [ServicePlatformShim.execute,idle,Option.bind_eq_bind,Option.bind_some,quiet.fetch,finish]
  · rw [inst] at read
    obtain ⟨_,_,eq⟩ := Prod.mk.inj (Option.some.inj read) |>.imp_right Prod.mk.inj
    unfold memory
    rw [same,← eq,ServicePlatformShimMerge.post]

theorem exact_length (h : ServicePlatform.Handoff initial ram)
    (start : Started ram mode scratch gf retire p x k) (s : Schedule) (last : Batch) (t : Tenant) :
    (execute ram scratch gf s last t).isSome ↔ s.length = k+49 := by
  constructor
  · intro ok
    apply (ServicePlatformRejoinDma.exact_length h start s last t).mp
    cases eq : ServicePlatformRejoinDma.execute ram scratch gf s last t with
    | none => simp [execute,eq] at ok
    | some => rfl
  · intro len
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,run,_⟩ := first h start s last t len
    exact Option.isSome_iff_exists.mpr ⟨_,run⟩

open ServicePlatformDma in
theorem witness (initial : Bytes) (scratch : St) (gf : Nat → Nat) :
    let ram := (ServiceDma.run Example.pre (ServiceLoader.load staged initial)).1
    ram 0x800000 = 0 ∧
    ∃ (p : ServiceRun.Pair staged 1 (fun _ => 0x20)) (x : XSt) (k : Nat)
      (o : Output) (e : Event) (w : XSt) (q : Output) (d : Event) (v : XSt) (out : Output) (z : XSt),
      Started ram ServiceModeSwitch.exampleInput scratch gf ServiceResume.silent p x k ∧
      k+49 ≤ 878 ∧ Called ram x scratch gf ServiceResume.silent p o e w q d v out z ∧
      execute ram scratch gf (Example.busy (k+48)) Example.last .b =
        some (z,memory v,Example.transcript (k+48)) ∧
      memory v 0x800000 = 0xa5 := by
  let ram := (ServiceDma.run Example.pre (ServiceLoader.load staged initial)).1
  have h : ServicePlatform.Handoff initial ram := ⟨Example.pre,rfl⟩
  obtain ⟨zero,p,x,k,_,start,bound,_⟩ := ServicePlatformDma.witness initial scratch gf
  obtain ⟨o,e,w,q,d,v,out,z,_,_,_,r,run,_,same⟩ := first h start (Example.busy (k+48)) Example.last .b
    (by simp [Example.busy])
  obtain ⟨value,replies⟩ := Example.observed ram (k+48)
  refine ⟨zero,p,x,k,o,e,w,q,d,v,out,z,start,bound,r,?_,?_⟩
  · rw [run,replies]
  · rw [same,outside _ _ _ (by unfold ServicePlatform.reserved; decide),value]

#print axioms first
#print axioms exact_length
#print axioms witness
end FormLang.Architecture.ServicePlatformShimDma
