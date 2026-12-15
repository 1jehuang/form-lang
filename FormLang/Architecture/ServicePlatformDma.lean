import FormLang.Architecture.ServicePlatformDmaFirst

/-! Sequential DMA through walked paired startup. `paired` fixes one
launched machine and cost before choosing the instruction roots or traffic.
`protected_prefix` and `replies` describe every cut and its device view.
All device reads and writes must go through `Hardware.ServiceDma.Effective`.
No bypass, racing CPU or device operations, or independent changes to RAM
are allowed. No hardware IOMMU, liveness, cycle or timing claim. -/
namespace FormLang.Architecture.ServicePlatformDma
open Backend.X64 Backend.X64ShippedAccept BootByteWalk Hardware
open ServicePlatform (reserved)
open ServicePlatformRun (Started)
open Sys.X86Trap (St)
open Sys.KBootPages (Tenant)

/-- Quantify over incoming RAM, pre-handoff traffic, and admissible launch
conditions. Interleaved traffic is chosen *after* the guest pair. The bound
counts the usual slices only, not DMA, walks, or the extra return. -/
theorem paired {B : Nat} {lsr : Nat → Nat} {mode : ServiceModeSwitch.Input}
    (initial : Bytes) (pre : Batch) (ready : ServiceModeSwitch.Ready mode) (scratch : St)
    (gf : Nat → Nat) (retire : BootInterrupt.Hook) (uart : BootSerialReturn.Within B lsr) :
    let ram := (ServiceDma.run pre (ServiceLoader.load staged initial)).1
    ∃ (p : ServiceRun.Pair staged B lsr) (x : XSt) (k : Nat),
      Started ram mode scratch gf retire p x k ∧ k+49 ≤ 878 ∧
      p.counted + 44 + (k+49) ≤ 23897 + 2*BootSerialReturn.rowBound B ∧
      ∀ (s : Schedule) (last : Batch) (t : Tenant),
        ((startup ram s last).isSome ↔ s.length ≤ k+49) ∧
        ((execute ram scratch s last t).isSome ↔ s.length = k+49) ∧
        (s.length = k+49 → ∃ o, Entry ram x scratch gf retire p s last t o) := by
  let ram := (ServiceDma.run pre (ServiceLoader.load staged initial)).1
  have h : ServicePlatform.Handoff initial ram := ⟨pre,rfl⟩
  obtain ⟨p,x,k,started⟩ := ServicePlatformRun.execute h ready scratch gf retire uart
  obtain ⟨c,cost⟩ := started.connected h
  exact ⟨p,x,k,started,c.bound,cost,fun s last t =>
    ⟨length_iff h started s last,exact_length h started s last t,first h started s last t⟩⟩

namespace Example
open MemoryAccess

/-- Two adjacent virtual addresses point at opposite sides of the upper
reservation boundary. Only the exterior byte is accessible. -/
private def env : MemoryAccess.Env := ⟨2,0x800001,fun a =>
  if a = 0 then some ⟨0x800000,true,true,.ram⟩ else some ⟨0x7fffff,false,false,.ram⟩⟩

private theorem allowed (op : Access) (a p : Nat) (h : check env op a = .ok p) : p = 0x800000 := by
  cases a with
  | zero => cases op <;> exact (Except.ok.inj h).symm
  | succ a => cases op <;> cases a <;> contradiction

private def device : ServiceDma.Effective reserved where
  controller := ⟨fun _ => env,fun _ p => p = 0x800000,fun _ => allowed .write⟩
  readable := fun _ p => p = 0x800000
  readConfined := fun _ => allowed .read
  readExcluded := by intro d p hp; unfold reserved at hp; omega
  writeExcluded := by intro d p hp; change p ≠ 0x800000; unfold reserved at hp; omega

def pre : Batch := [.write device 0 0 1 0]

/-- A successful write before the SUB, then a read before every other
instruction. The reads must see the write across all the intervening steps. -/
def busy (n : Nat) : Schedule :=
  (.a,[.write device 0 0 1 0xa5]) :: List.replicate n (.b,[.read device 0 0 1])

/-- A failed two-byte write, a denied read, and successful readback.
A partial store before the fault would have destroyed the readback. -/
def last : Batch := [.write device 0 0 2 0,.read device 0 1 1,.read device 0 0 1]

def faults : List ServiceDma.Reply :=
  [.writeFault (.fault .permission 1),.read (.error (.fault .permission 1)),.read (.ok 0xa5)]

def transcript (n : Nat) : List ServiceDma.Reply :=
  .written :: (List.replicate n (.read (.ok 0xa5)) ++ faults)

private theorem reads (m : Bytes) (value : m 0x800000 = 0xa5) (n : Nat) :
    ServiceDma.run (requests last (List.replicate n (.b,[.read device 0 0 1]))) m =
      (m,List.replicate n (.read (.ok 0xa5)) ++ faults) := by
  induction n with
  | zero =>
    change (m,[ServiceDma.Reply.writeFault (.fault .permission 1),.read (.error (.fault .permission 1)),
      .read (.ok (m 0x800000).toNat)]) = _
    rw [value]; rfl
  | succ n ih =>
    have read : ServiceDma.step (.read device 0 0 1) m = (m,.read (.ok (m 0x800000).toNat)) := rfl
    simp only [List.replicate_succ,requests,List.singleton_append,ServiceDma.run,read,ih,value]
    rfl

theorem observed (m : Bytes) (n : Nat) :
    let d := ServiceDma.run (requests last (busy n)) m
    d.1 0x800000 = 0xa5 ∧ d.2 = transcript n := by
  let next : Bytes := fun a => if a = 0x800000 then 0xa5 else m a
  have write : ServiceDma.step (.write device 0 0 1 0xa5) m = (next,.written) := rfl
  simp only [busy,requests,List.singleton_append,ServiceDma.run,write,reads next rfl n]
  exact ⟨rfl,rfl⟩

end Example

/-- Nonempty checked traffic at handoff and at *every* instruction boundary.
The device changes a byte from zero to 165. Both permission faults and the
subsequent value are observed on this same successful paired run. -/
theorem witness (initial : Bytes) (scratch : St) (gf : Nat → Nat) :
    let ram := (ServiceDma.run Example.pre (ServiceLoader.load staged initial)).1
    ram 0x800000 = 0 ∧
    ∃ (p : ServiceRun.Pair staged 1 (fun _ => 0x20)) (x : XSt) (k : Nat) (o : ServicePlatformFirstResume.Output),
      Started ram ServiceModeSwitch.exampleInput scratch gf ServiceResume.silent p x k ∧
      k+49 ≤ 878 ∧ p.counted + 44 + (k+49) ≤ 25733 ∧
      Entry ram x scratch gf ServiceResume.silent p (Example.busy (k+48)) Example.last .b o ∧
      execute ram scratch (Example.busy (k+48)) Example.last .b = some (o,Example.transcript (k+48)) ∧
      o.ram 0x800000 = 0xa5 ∧ ServicePlatformFirst.afterFetch o.ram 0x800000 = 0xa5 := by
  let ram := (ServiceDma.run Example.pre (ServiceLoader.load staged initial)).1
  obtain ⟨p,x,k,started,bound,cost,all⟩ := paired initial Example.pre ServiceModeSwitch.witness
    scratch gf ServiceResume.silent BootSerialReturn.within_ready
  have len : (Example.busy (k+48)).length = k+49 := by simp [Example.busy]
  obtain ⟨o,e⟩ := (all _ Example.last .b).2.2 len
  obtain ⟨value,replies⟩ := Example.observed ram (k+48)
  obtain ⟨quiet,_,atReturn,atFetch⟩ := e.comparison
  have ext : ¬ reserved 0x800000 := by unfold reserved; decide
  refine ⟨rfl,p,x,k,o,started,bound,cost,e,?_,?_,?_⟩
  · rw [e.result,replies]
  · rw [atReturn,outside _ _ _ ext]; exact value
  · rw [atFetch,outside _ _ _ ext]; exact value

#print axioms paired
#print axioms Example.observed
#print axioms witness
end FormLang.Architecture.ServicePlatformDma
