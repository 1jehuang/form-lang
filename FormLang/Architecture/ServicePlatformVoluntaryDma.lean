import FormLang.Architecture.ServicePlatformVoluntary
import FormLang.Architecture.ServicePlatformVoluntaryPair
import FormLang.Architecture.ServicePlatformVoluntaryFinish
import FormLang.Architecture.ServicePlatformExitDma

/-! Both voluntary handlers feed the live A rejoin and exit delivery, for any checked DMA schedule. -/
namespace FormLang.Architecture.ServicePlatformVoluntaryDma
open Backend.X64 Backend.X64ShippedAccept BootByteWalk Hardware
open Sys.KBootPages (Tenant)
open Sys.X86Trap (St)
open BootSerialReturn (S Within)
open ServicePlatformDma (Schedule Batch requests)
open ServicePlatformInitBytes (byte)
open ServicePlatformIntRun (Event)
open ServicePlatformFirstResume (Output)
open ServicePlatformRun (Started)
open ServicePlatformVoluntary (Passed next restore)
open ServicePlatformVoluntaryPeer (Same)

variable {initial ram : Bytes} {x : XSt} {B k : Nat} {lsr : Nat → Nat}
  {mode : ServiceModeSwitch.Input} {scratch : St} {gf : Nat → Nat}
  {retire : BootInterrupt.Hook} {p : ServiceRun.Pair staged B lsr}

def execute (ram : Bytes) (scratch : St) (gf : Nat → Nat) (s : Schedule) (last : Batch)
    (t : Tenant) (a b f : Nat) (ip : Nat := 0x100049) : Option (XSt × Event × List ServiceDma.Reply) := do
  let (o,rs) ← ServicePlatformDma.execute ram scratch s last t ip
  let q ← next false o scratch gf a
  let out ← next true q scratch gf b
  let (op,n,m) ← ServicePlatformRejoinFetch.fetch out
  let (y,e) ← ServicePlatformExitRun.finish out op n m gf f
  return (y,e,rs)

/-- The second interrupt is delivered on the output of the first restore.
Only the fields consumed by delivery and the next fetch are transported. -/
theorem passes {o e w q d v out} (h : ServicePlatform.Handoff initial ram)
    (r : ServicePlatformRejoin.Resumed ram x scratch gf retire p o e w q d v out) :
    ∃ u z q' out', Passed o e w u false ∧ Passed q' d v z true ∧ Same q' q ∧ Same out' out ∧
      (∀ a, next false o scratch gf a = if a = 80 then some q' else none) ∧
      (∀ b, next true q' scratch gf b = if b = 80 then some out' else none) := by
  have two := r.selected
  have one := two.delivered.resumed.selected
  obtain ⟨sa,sb⟩ := ServicePlatformVoluntaryPair.states h r
  obtain ⟨u,pa⟩ := ServicePlatformVoluntary.execute sa one.live
  obtain ⟨z,pb⟩ := ServicePlatformVoluntary.execute sb two.live
  obtain ⟨q',sq,aEq⟩ := restore (q := o) ⟨rfl,rfl,rfl,rfl,rfl⟩ one.delivered.run pa
    two.delivered.resumed.returned.execute
  obtain ⟨out',so,bEq⟩ := restore sq two.delivered.run pb r.returned.execute
  refine ⟨u,z,q',out',pa,⟨?_,pb.root,pb.pick,pb.bytes⟩,sq,so,aEq,bEq⟩
  intro lsr
  rw [ServicePlatformVoluntaryEvent.cpu sq true d]
  exact pb.path lsr

theorem eq (h : ServicePlatform.Handoff initial ram)
    (st : Started ram mode scratch gf retire p x k) (s : Schedule) (last : Batch) (t : Tenant)
    (a b f : Nat) : execute ram scratch gf s last t a b f =
      if a = 80 ∧ b = 80 then ServicePlatformExitDma.execute ram scratch gf s last t f else none := by
  by_cases len : s.length = k+49
  · obtain ⟨o,e,w,q,d,v,out,_,_,entry,r,run,_⟩ := ServicePlatformRejoinDma.first h st s last t len
    obtain ⟨_,_,q',out',_,_,_,so,aEq,bEq⟩ := passes h r
    simp only [execute,entry.result,Option.bind_eq_bind,Option.bind_some,aEq]
    by_cases ha : a = 80
    · simp only [ite_eq_left ha,and_iff_right ha,Option.bind_some,bEq]
      by_cases hb : b = 80
      · simp only [ite_eq_left hb,Option.bind_some,ServicePlatformExitDma.execute,run,
          ServicePlatformVoluntaryFinish.fetch so,r.fetch,ServicePlatformVoluntaryFinish.finish so,
          Option.bind_eq_bind]
      · simp only [ite_eq_right hb,Option.bind_none]
    · simp only [ha,false_and,ite_false,Option.bind_none]
  · have off := mt (ServicePlatformDma.exact_length h st s last t).mp len
    have other := mt (ServicePlatformRejoinDma.exact_length h st s last t).mp len
    simp only [Option.not_isSome_iff_eq_none] at off other
    simp [execute,ServicePlatformExitDma.execute,off,other]

theorem fixed (h : ServicePlatform.Handoff initial ram)
    (st : Started ram mode scratch gf retire p x k) (s : Schedule) (last : Batch) (t : Tenant) (f : Nat) :
    execute ram scratch gf s last t 80 80 f = ServicePlatformExitDma.execute ram scratch gf s last t f :=
  (eq h st s last t 80 80 f).trans (ite_eq_left ⟨rfl,rfl⟩)

theorem exact_length (h : ServicePlatform.Handoff initial ram)
    (st : Started ram mode scratch gf retire p x k) (s : Schedule) (last : Batch) (t : Tenant)
    (a b f : Nat) : (execute ram scratch gf s last t a b f).isSome ↔
      s.length = k+49 ∧ a = 80 ∧ b = 80 ∧ f = 60 := by
  rw [eq h st]
  split
  · next h80 => simp only [ServicePlatformExitDma.exact_length h st,h80.1,h80.2,true_and]
  · next bad => exact ⟨by simp,fun r => (bad ⟨r.2.1,r.2.2.1⟩).elim⟩

#print axioms passes
#print axioms eq
#print axioms fixed
#print axioms exact_length
end FormLang.Architecture.ServicePlatformVoluntaryDma
