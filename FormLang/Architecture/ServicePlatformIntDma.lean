import FormLang.Architecture.ServicePlatformInt
import FormLang.Architecture.ServicePlatformIntMerge
import FormLang.Architecture.ServicePlatformDma

/-! Checked, serial device batches may occur before each startup instruction
and once before the first job gate. No DMA during the return, user fetch,
interrupt or stub. Device replies and the exterior are not erased when the
reference run is used to compare reserved memory at the common label. -/
namespace FormLang.Architecture.ServicePlatformIntDma
open Backend.X64 Backend.X64ShippedAccept BootByteWalk Hardware
open Sys.KBootPages (Tenant)
open Sys.X86Trap (St)
open ServicePlatformRun (Started)
open ServicePlatformIntRun (Event)
open ServicePlatformInt (Delivered)
open ServicePlatformDma (Batch Schedule roots requests merge)

/-- Keep the replies of the actual startup, even on batches with faults. -/
def execute (ram : Bytes) (scratch : St) (gf : Nat → Nat) (s : Schedule) (last : Batch)
    (t : Tenant) : Option (Event × List ServiceDma.Reply) := do
  let (o,rs) ← ServicePlatformDma.execute ram scratch s last t
  let e ← ServicePlatformIntRun.run o gf
  return (e,rs)

variable {initial ram : Bytes} {x : XSt} {B k : Nat} {lsr : Nat → Nat}
  {mode : ServiceModeSwitch.Input} {scratch : St} {gf : Nat → Nat}
  {retire : BootInterrupt.Hook} {p : ServiceRun.Pair staged B lsr}
  {s : Schedule} {last : Batch} {t : Tenant} {o : ServicePlatformFirstResume.Output}

/-- Continue the same interleaved entry, without restarting from quiet RAM. -/
theorem deliver (h : ServicePlatform.Handoff initial ram)
    (start : Started ram mode scratch gf retire p x k) (len : s.length = k+49)
    (entry : ServicePlatformDma.Entry ram x scratch gf retire p s last t o) :
    ∃ e, Delivered ram x scratch gf retire p o e :=
  ServicePlatformInt.deliver h start ((ServicePlatformDma.roots_length s).trans len)
    entry.restore (ServicePlatformDma.inside _ _) entry.tables entry.joined

/-- Compare against the quiet *event*. The same bytes, not just the same
four table marks, agree everywhere in the reservation. -/
theorem compare (h : ServicePlatform.Handoff initial ram)
    (start : Started ram mode scratch gf retire p x k) (len : s.length = k+49)
    (entry : ServicePlatformDma.Entry ram x scratch gf retire p s last t o)
    {e : Event} (d : Delivered ram x scratch gf retire p o e) :
    ∃ q, ServicePlatformInt.execute ram scratch gf (roots s) t = some q ∧
      e.ram = merge q.ram (ServiceDma.run (requests last s) ram).1 := by
  obtain ⟨quiet,ref,_,post⟩ := entry.comparison
  obtain ⟨o',q,base,done,exec⟩ := ServicePlatformInt.first h start (roots s) t
    ((ServicePlatformDma.roots_length s).trans len)
  have eq := Option.some.inj (ref.symm.trans base.1)
  subst quiet
  have active := entry.restore
  have idle := base.2.1
  refine ⟨q,exec,?_⟩
  rw [d.bytes,post,done.bytes]
  exact ServicePlatformIntMerge.saved_merge active.first active.top idle.first idle.top _ _

theorem first (h : ServicePlatform.Handoff initial ram)
    (start : Started ram mode scratch gf retire p x k) (s : Schedule) (last : Batch) (t : Tenant)
    (len : s.length = k+49) :
    let dev := ServiceDma.run (requests last s) ram
    ∃ o e q, ServicePlatformDma.Entry ram x scratch gf retire p s last t o ∧
      Delivered ram x scratch gf retire p o e ∧
      execute ram scratch gf s last t = some (e,dev.2) ∧
      ServicePlatformInt.execute ram scratch gf (roots s) t = some q ∧ e.ram = merge q.ram dev.1 := by
  obtain ⟨o,entry⟩ := ServicePlatformDma.first h start s last t len
  obtain ⟨e,d⟩ := deliver h start len entry
  obtain ⟨q,exec,same⟩ := compare h start len entry d
  refine ⟨o,e,q,entry,d,?_,exec,same⟩
  simp only [execute,entry.result,Option.bind_eq_bind,Option.bind_some,d.run,pure]

theorem exact_length (h : ServicePlatform.Handoff initial ram)
    (start : Started ram mode scratch gf retire p x k) (s : Schedule) (last : Batch) (t : Tenant) :
    (execute ram scratch gf s last t).isSome ↔ s.length = k+49 := by
  constructor
  · intro ok
    apply (ServicePlatformDma.exact_length h start s last t).mp
    cases eq : ServicePlatformDma.execute ram scratch s last t with
    | none => simp [execute,eq] at ok
    | some => rfl
  · intro len
    obtain ⟨_,_,_,_,_,run,_⟩ := first h start s last t len
    exact Option.isSome_iff_exists.mpr ⟨_,run⟩

open ServicePlatformDma in
/-- One external write, reads before the remaining instructions, two faults
and a final successful read. The exterior byte survives the seven pushes. -/
theorem witness (initial : Bytes) (scratch : St) (gf : Nat → Nat) :
    let ram := (ServiceDma.run Example.pre (ServiceLoader.load staged initial)).1
    ram 0x800000 = 0 ∧
    ∃ (p : ServiceRun.Pair staged 1 (fun _ => 0x20)) (x : XSt) (k : Nat)
      (o : ServicePlatformFirstResume.Output) (e : Event),
      Started ram ServiceModeSwitch.exampleInput scratch gf ServiceResume.silent p x k ∧
      k+49 ≤ 878 ∧ Delivered ram x scratch gf ServiceResume.silent p o e ∧
      execute ram scratch gf (Example.busy (k+48)) Example.last .b = some (e,Example.transcript (k+48)) ∧
      e.ram 0x800000 = 0xa5 := by
  let ram := (ServiceDma.run Example.pre (ServiceLoader.load staged initial)).1
  have h : ServicePlatform.Handoff initial ram := ⟨Example.pre,rfl⟩
  obtain ⟨zero,p,x,k,o,start,bound,_,entry,run,_,value⟩ := ServicePlatformDma.witness initial scratch gf
  have len : (Example.busy (k+48)).length = k+49 := by simp [Example.busy]
  obtain ⟨e,d⟩ := deliver h start len entry
  refine ⟨zero,p,x,k,o,e,start,bound,d,?_,(d.outside _ (by decide)).trans value⟩
  simp only [execute,run,Option.bind_eq_bind,Option.bind_some,d.run,pure]

#print axioms deliver
#print axioms compare
#print axioms first
#print axioms exact_length
#print axioms witness
end FormLang.Architecture.ServicePlatformIntDma
