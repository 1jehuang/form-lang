import FormLang.Architecture.ServiceResidentFabricContract

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll.Fabric
open Backend.X64
open ServicePilotWirePoll (Status)
open ServiceResidentWipe ServiceResidentBus
open BootByteWalk (Bytes)
open Nonce.Shared (backing fill blend)

open Sys.KResident (Header Batch)
open Sys.KResident.Review (Book)

/-- Here the CPU deadline counts the header, not guest calls. The same
post-pulse state feeds the separate, projected loop and terminal proof. -/
structure Paid (ram : Bytes) (x : XSt) (f : Controller.Inputs) (st d : Status) (j : Nat)
    (h : Header) (bs : List Batch) (t : Sys.KResident.Stream.Trace) (u : Sys.KResident.State) (n : Book)
    (v : S) : Prop where
  start : Started ram x st d h v
  clock : ∀ ie, Limit x ie st d (price v.reads h) (.header v)
  all : ∀ ie q, ticks q = price v.reads h →
    let z := Nonce.Shared.traffic x q
    let r := overlay z.1 v
    execute x ie st d q = some (.header r,z.2) ∧ Installed ram x h r ∧
      ∃ rs y k, Complete ram x f h bs t u n st j r rs y k

theorem paid {ram cpu plan x h m xs u n bs t v st d j} (boot : Startup.Run ram cpu plan x)
    (a : Started ram x st d h v) (verified : ServiceResident.Grant.Verified h m xs u n bs t)
    (f : Controller.Inputs) (w : Traffic.Walk st 0 (Traffic.schedule h bs) j true (Traffic.schedule h bs)) :
    Paid ram x f st d j h bs t u n v :=
  ⟨a,fun ie => limit boot (a.clock ie),resume boot a verified f w⟩

/-- This alternative form starts with an observed successful run instead
of a given tick count. Its result is for that very machine, not a copy. -/
theorem Paid.observed {ram x f st d j h bs t u n v ie q s out}
    (a : Paid ram x f st d j h bs t u n v) (r : execute x ie st d q = some (.header s,out))
    (pc : s.pc = 0x11e428) :
    ticks q = price s.reads h ∧ Installed ram x h s ∧
      ∃ rs y k, Complete ram x f h bs t u n st j s rs y k := by
  have time := ((a.clock ie).first q).mp ⟨_,_,r,pc⟩
  obtain ⟨run,live,c⟩ := a.all ie q time
  have eq := State.header.inj (Prod.mk.inj (Option.some.inj (r.symm.trans run))).1
  subst s
  exact ⟨time,live,c⟩

#print axioms paid
#print axioms Paid.observed

end FormLang.Architecture.ServiceResidentWitnessElf.Enroll.Fabric
