import FormLang.Architecture.ServiceResidentNotifyBoot

namespace FormLang.Architecture.ServiceResidentWitnessElf.Notify
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Done (attempted wrote Delivered price)
open Sys.KResident (putLE Entry)

open Relay

private theorem returning {x ie st d f n s t v} (path : Mask.Trail st d (n+1) s t)
    (z : s.base.m.mem 0x109000 = 0)
    (r : Relay.step x ie st d f (.active s) = some (.active v)) : v.base.m.mem 0x109000 = 0 := by
  obtain ⟨a,u,e,_⟩ := path
  have lo := a.lo
  have hi := a.hi
  have outside : ¬packet s.pc := by unfold packet Submit.site; omega
  have off : ¬Done.Site s.pc := by unfold Done.Site; omega
  rw [Relay.step, ite_eq_right outside, Done.stepAt, Done.tick, ite_eq_right off,
      Mask.advance, ite_eq_right (by omega), e, Option.map_some, Done.hand] at r
  split at r
  · cases r
  · cases r
    have one : Mask.Trail st d 1 s v := ⟨a,v,e,rfl⟩
    exact (one.keep _ (by unfold Mask.Away; decide)).trans z

private theorem active_cut {ram c plan x ie st d f n v} (boot : Startup.Run ram c plan x)
    (p : Relay.launch x ie st d f n = some (.active v)) : v.base.m.mem 0x109000 = 0 := by
  induction n generalizing v with
  | zero => cases p
  | succ n ih =>
    unfold Relay.launch at p
    rw [cpu_add] at p
    obtain ⟨t,e,r⟩ := Option.bind_eq_some_iff.mp p
    rw [Relay.cpu] at r
    obtain ⟨w,j,eq⟩ := Option.bind_eq_some_iff.mp r
    cases eq
    cases Relay.reached (n := n) boot e with
    | @front m _ path off =>
      rw [initial_step boot path off] at j
      have next : Done.launch x ie st d f (m+1) = some (.active v) := by
        unfold Done.launch at path ⊢
        rw [Done.runAt_add,path]
        change Done.runAt x ie st d f 1 _ = _
        rw [Done.runAt,j]; rfl
      cases Done.Bus.reached boot next with
      | active a run _ _ =>
        exact ((a.path run).effect.1 _ (by unfold Mask.Away; decide)).trans a.start.held.idle
    | back path _ _ _ => exact returning path (ih e) j
    | @wipe s w _ =>
      change Done.stepAt x ie st d f (.scrub s w) = _ at j
      rw [Done.stepAt] at j
      obtain ⟨_,_,bad⟩ := Option.map_eq_some_iff.mp j
      contradiction
    | @row k s t path target _ =>
      cases k with
      | succ k =>
        obtain ⟨acc,y,h,_⟩ := path
        rw [packet_step acc,h] at j
        cases j
        have one : Submit.Trail st d 1 s v := ⟨acc,v,h,rfl⟩
        exact (one.keep _ (by unfold Submit.Away; decide)).trans (ih e)
      | zero =>
        obtain rfl : s = t := path
        cases target with
        | probe pc => rw [end_step pc] at j; contradiction
        | failure _ tr _ => exact returning tr (ih e) j

/-- In the fixed 64-bit resident projection, the same served CPU has a clear token. -/
theorem inactive {ram cpu plan x inputs st d j h b bs t u n p lo hi ie irq q v rs y last cost}
    (boot : Startup.Run ram cpu plan x)
    (a : Packet.Dispatch ram x inputs st d j h b bs t u n p lo hi)
    (actual : Relay.execute x ie st d irq q = some (.active v,rs))
    (served : Submit.Served ram x inputs h b bs t u n st j y v last cost) :
    (machine y).m.mem 0x109000 = 0 := by
  -- The invariant holds at every active cut, even before terminal dispatch.
  rw [← (Refusal.common served).2 _ (by unfold Scheduler.Private; omega)]
  obtain ⟨w,c⟩ := Relay.cut boot actual
  have eq := c.state.state
  cases w with
  | active s =>
    cases eq
    change Nonce.Shared.fill (Nonce.Shared.traffic x q).1 s.base.m.mem 0x109000 = 0
    exact (Nonce.Shared.fill_safe _ _ _ (by decide)).trans (active_cut boot c.path)
  | _ => contradiction

#print axioms inactive
end FormLang.Architecture.ServiceResidentWitnessElf.Notify
