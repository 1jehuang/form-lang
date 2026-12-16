import FormLang.Architecture.ServiceResidentDeclineReset
import FormLang.Architecture.ServiceResidentSubmitSegment

namespace FormLang.Architecture.ServiceResidentWitnessElf.Submit
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident hiding store
open Enroll (S Core machine point)
open ServiceResidentPacked (store write base place)
open Traffic (Walk Poll receive)
open ServiceResident.Raw (Follows Oversize)
open ServiceResidentWipe ServiceResidentBus
open Enroll.Fabric (overlay)

/-- Factor arbitrary device pulses across the remaining mask instructions and
all subsequent cleanup prefixes, including failed CPU continuations. -/
theorem post_factor {ram cpu plan x st d n s v} (boot : Startup.Run ram cpu plan x)
    (path : Mask.Trail st d n s v) (pc : v.pc = 0x1003da) (fixed : Enroll.Fabric.Fixed x v)
    (map : ServiceResidentBus.Certified (machine v) 0x1003da false 20523)
    (ie : Bool) (f : Mask.Supply) {m : BootByteWalk.Bytes}
    (ready : ServiceResidentPages.Ready resident m) (q : List Pulse) :
    Done.Bus.run x ie st d f q (Done.Bus.install m (Done.hand ie s)) =
      (Done.runAt x ie st d f (ticks q) (Done.hand ie s)).map
        (Done.Bus.merge (ServiceResidentDma.run resident (events q) m)) := by
  induction q generalizing s n m with
  | nil => rfl
  | cons p q ih =>
    cases n with
    | zero =>
      rw [show s = v from path]
      refine Done.Bus.Compatible.evolve (Done.Bus.compatible boot ie st d f) boot ?_ ready _
      simp only [Done.hand, pc, ite_true]
      exact .scrub fixed ⟨⟨false,map.toMapped⟩,0,rfl⟩
    | succ n =>
      obtain ⟨a,u,step,rest⟩ := path
      have lo := a.lo
      have hi := a.hi
      have hand : Done.hand ie s = .active s := by
        simp only [Done.hand, ite_eq_right (show s.pc ≠ 0x1003da by omega)]
      cases p with
      | cpu =>
        have off : ¬Done.Site s.pc := by unfold Done.Site; omega
        have call : s.pc ≠ 0x1005f9 := by omega
        rw [hand, Done.Bus.run, ticks, events, Done.runAt]
        simp only [Done.Bus.install, Done.stepAt, Done.tick, show (overlay m s).pc = s.pc from rfl,
          ite_eq_right off, Mask.advance, ite_eq_right call, Done.Bus.mask_step a, step,
          Option.map_some, Done.Bus.hand_install]
        exact ih rest ready
      | io e =>
        have live := (ServiceResidentDma.history ready [e]).1
        have mem : Done.Bus.memory (Done.Bus.install m (Done.hand ie s)) =
            Nonce.Shared.blend (Prime.image s.base.m.mem) m := by
          rw [hand]; exact image m s
        rw [Done.Bus.run, mem, Nonce.Shared.commute _ ready, ticks]
        dsimp only
        rw [Done.Bus.twice, Done.Bus.absorb, ih (n := n+1) ⟨a,u,step,rest⟩ live]
        rw [show events (.io e :: q) = [e] ++ events q from rfl, ServiceResidentDma.run_append]
        cases Done.runAt x ie st d f (ticks q) (Done.hand ie s) <;> rfl

#print axioms post_factor
end FormLang.Architecture.ServiceResidentWitnessElf.Submit
