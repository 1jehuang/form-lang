import FormLang.Architecture.ServicePlatformInvoke
import FormLang.Architecture.ServicePlatformInvokeMerge

/-! The same checked traffic as at CALL. No new device action occurs
inside the wrapper. Compare the entire byte map by relating both sets of
save slots to the same paired job, not by assuming equality of CPUs. -/
namespace FormLang.Architecture.ServicePlatformInvokeDma
open Backend.X64 Backend.X64ShippedAccept Hardware
open BootByteWalk (Bytes word)
open Sys.KBootPages (Tenant)
open Sys.X86Trap (St)
open ServicePlatformRun (Started)
open ServicePlatformDma (Schedule Batch roots requests merge)
open ServicePlatformShim (Called memory)
open ServicePlatformShimReturn (publish)
open ServicePlatformInvoke (finish Pending)
open ServicePlatformInvokePost renaming post → afterStores

def execute (ram : Bytes) (scratch : St) (gf : Nat → Nat) (s : Schedule) (last : Batch)
    (t : Tenant) (n : Nat) : Option (Nat × XSt × Bytes × List ServiceDma.Reply) := do
  let (z,m,rs) ← ServicePlatformShimDma.execute ram scratch gf s last t
  let (ip,u,b) ← finish n z m
  return (ip,u,b,rs)

variable {initial ram dev m m' : Bytes} {x v v' z z' y y' : XSt} {B k : Nat} {lsr gf : Nat → Nat}
  {mode : ServiceModeSwitch.Input} {scratch : St} {retire : BootInterrupt.Hook}
  {p : ServiceRun.Pair staged B lsr}

theorem compare (a : Pending p x v z y m) (b : Pending p x v' z' y' m')
    (same : memory v = merge (memory v') dev) :
    m = merge m' dev ∧ afterStores m = merge (afterStores m') dev :=
  ServicePlatformInvokeMerge.merge same a.trace.keeps b.trace.keeps fun j hj =>
    (a.trace.slots j hj).trans (b.trace.slots j hj).symm

/-- The quiet and device runs have the same reserved bytes both just before
RET and at the decoded exit INT. Exterior bytes and replies are exact. -/
theorem first (h : ServicePlatform.Handoff initial ram)
    (start : Started ram mode scratch gf retire p x k) (s : Schedule) (last : Batch) (t : Tenant)
    (len : s.length = k+49) :
    let dev := ServiceDma.run (requests last s) ram
    ∃ o e w q d v out z y m y' m', ServicePlatformDma.Entry ram x scratch gf retire p s last t o ∧
      Called ram x scratch gf retire p o e w q d v out z ∧ Pending p x v z y m ∧
      execute ram scratch gf s last t 60 = some (0x200044,publish y,afterStores m,dev.2) ∧
      ServicePlatformInvoke.execute ram scratch gf (roots s) t 60 =
        some (0x200044,publish y',afterStores m') ∧
      m = merge m' dev.1 ∧ afterStores m = merge (afterStores m') dev.1 := by
  obtain ⟨o,e,w,q,d,v,out,z,v',_,entry,c,used,idle,same⟩ :=
    ServicePlatformShimDma.first h start s last t len
  obtain ⟨y,m,a⟩ := ServicePlatformInvoke.complete c (ServicePlatformInvokeText.device h start entry c)
  obtain ⟨_,_,_,_,_,u,_,_,f,c',quiet⟩ := ServicePlatformShim.first h start (roots s) t
    ((ServicePlatformDma.roots_length s).trans len)
  obtain ⟨y',m',b⟩ := ServicePlatformInvoke.complete c' (ServicePlatformInvokeText.quiet h start f c')
  have eq : memory v' = memory u := congrArg Prod.snd (Option.some.inj (idle.symm.trans quiet))
  rw [eq] at same
  refine ⟨o,e,w,q,d,v,out,z,y,m,y',m',entry,c,a,?_,?_,compare a b same⟩
  · simp only [execute,used,Option.bind_eq_bind,Option.bind_some,a.done,pure]
  · rw [ServicePlatformInvoke.execute,quiet]; exact b.done

theorem exact_length (h : ServicePlatform.Handoff initial ram)
    (start : Started ram mode scratch gf retire p x k) (s : Schedule) (last : Batch) (t : Tenant) (n : Nat) :
    (execute ram scratch gf s last t n).isSome ↔ s.length = k+49 ∧ n = 60 := by
  by_cases len : s.length = k+49
  · obtain ⟨_,_,_,_,_,v,_,z,_,_,entry,c,call,_⟩ := ServicePlatformShimDma.first h start s last t len
    obtain ⟨_,_,a⟩ := ServicePlatformInvoke.complete c (ServicePlatformInvokeText.device h start entry c)
    rw [execute,call,and_iff_right len,← a.fuel n]
    simp only [Option.bind_eq_bind,Option.bind_some]
    cases finish n z (memory v) with
    | none => rfl
    | some b => obtain ⟨_,_,_⟩ := b; rfl
  · have fail := mt (ServicePlatformShimDma.exact_length h start s last t).mp len
    cases eq : ServicePlatformShimDma.execute ram scratch gf s last t with
    | none => simp [execute,eq,len]
    | some => exact False.elim (fail (by rw [eq]; rfl))

open ServicePlatformDma in
theorem witness (initial : Bytes) (scratch : St) (gf : Nat → Nat) :
    let ram := (ServiceDma.run Example.pre (ServiceLoader.load staged initial)).1
    ram 0x800000 = 0 ∧
    ∃ (p : ServiceRun.Pair staged 1 (fun _ => 0x20)) (x : XSt) (k : Nat) (v z y : XSt) (m : Bytes),
      Started ram ServiceModeSwitch.exampleInput scratch gf ServiceResume.silent p x k ∧
      k+49 ≤ 878 ∧ Pending p x v z y m ∧
      execute ram scratch gf (Example.busy (k+48)) Example.last .b 60 =
        some (0x200044,publish y,afterStores m,Example.transcript (k+48)) ∧
      afterStores m 0x800000 = 0xa5 := by
  let ram := (ServiceDma.run Example.pre (ServiceLoader.load staged initial)).1
  have h : ServicePlatform.Handoff initial ram := ⟨Example.pre,rfl⟩
  obtain ⟨zero,p,x,k,_,start,bound,_⟩ := ServicePlatformDma.witness initial scratch gf
  obtain ⟨_,_,_,_,_,v,_,z,y,m,_,_,_,_,r,run,_,_,same⟩ :=
    first h start (Example.busy (k+48)) Example.last .b (by simp [Example.busy])
  obtain ⟨value,replies⟩ := Example.observed ram (k+48)
  refine ⟨zero,p,x,k,v,z,y,m,start,bound,r,?_,?_⟩
  · rw [run,replies]
  · rw [same,outside _ _ _ (by unfold ServicePlatform.reserved; decide),value]

#print axioms compare
#print axioms first
#print axioms exact_length
#print axioms witness
end FormLang.Architecture.ServicePlatformInvokeDma
