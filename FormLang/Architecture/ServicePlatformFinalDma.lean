import FormLang.Architecture.ServicePlatformFinal

namespace FormLang.Architecture.ServicePlatformFinalDma
open Backend.X64 Backend.X64ShippedAccept BootByteWalk Hardware
open Backend.X64StagedRun (wire)
open Sys.X86Trap (St)
open ServicePlatformRun (Started)
open ServicePlatformInitBytes (byte)
open ServicePlatformDma

/-- The busy schedule's readback and faults survive both guests on the same
launch. The ready UART fixes both row prices and the monitored cursor. -/
theorem witness (initial : Bytes) (scratch : St) (gf : Nat → Nat) :
    let ram := (ServiceDma.run Example.pre (ServiceLoader.load staged initial)).1
    ram 0x800000 = 0 ∧
    ∃ (p : ServiceRun.Pair staged 1 (fun _ => 0x20)) (x : XSt) (k j : Nat) (r : ServicePlatformFinalRun.End),
      Started ram ServiceModeSwitch.exampleInput scratch gf ServiceResume.silent p x k ∧
      ServicePlatformFinal.Complete ram x scratch gf ServiceResume.silent p k j
        (Example.busy (k+48)) Example.last .b r ∧
      ServicePlatformFinalRun.run ram scratch gf (fun _ => 0x20) (Example.busy (k+48))
        Example.last .b 60 871 62 872 = some r ∧
      r.replies = Example.transcript (k+48) ∧ byte r.cpu 0x800000 = 0xa5 ∧
      r.observe (fun _ => 0x20) 1 = some (wire,33,119) := by
  let ram := (ServiceDma.run Example.pre (ServiceLoader.load staged initial)).1
  have h : ServicePlatform.Handoff initial ram := ⟨Example.pre,rfl⟩
  obtain ⟨zero,p,x,k,_,start,_⟩ := ServicePlatformDma.witness initial scratch gf
  obtain ⟨j,io⟩ := ServicePlatformConsole.console p BootSerialReturn.within_ready
  obtain ⟨r,c⟩ := ServicePlatformFinal.first h start BootSerialReturn.within_ready io
    (Example.busy (k+48)) Example.last .b (by simp [Example.busy])
  obtain ⟨value,replies⟩ := Example.observed ram (k+48)
  have cursor : j = 119 := Nat.le_antisymm io.reads.2 io.reads.1
  refine ⟨zero,p,x,k,j,r,start,c,?_,c.replies.trans replies,
    (c.exterior _ (by unfold ServicePlatform.reserved; decide)).trans value,?_⟩
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,a,_,_,_,b,_⟩ := c.chain
    have ra : r.first.reads = 52 := Nat.le_antisymm a.reads.2 a.reads.1
    have rb : r.second.reads = 52 := Nat.le_antisymm b.reads.2 b.reads.1
    rw [c.exact,c.prices.1,c.prices.2,ra,rb,ite_eq_left ⟨rfl,rfl,rfl,rfl⟩]
  · rw [c.observed,cursor]

#print axioms witness
end FormLang.Architecture.ServicePlatformFinalDma
