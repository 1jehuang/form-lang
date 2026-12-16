import FormLang.Architecture.ServiceResidentInterleavePhase
import FormLang.Architecture.ServiceResidentInterleaveBase
import FormLang.Architecture.ServiceResidentInterleaveFrame

namespace FormLang.Architecture.ServiceResidentWitnessElf.Done.Bus
open Backend.X64
open ServicePilotWirePoll (Status)
open ServiceResidentWipe ServiceResidentBus
open BootByteWalk (Bytes)
open Nonce.Shared (backing fill blend)
open Enroll (S Core machine point)
open Enroll.Fabric (overlay)

variable {ram cpu plan x ie st d f n s t h}

private theorem arriving {v} (boot : Startup.Run ram cpu plan x)
    (p : Enroll.launch x ie st d n = some v) : Reached x ie st d f (arrive v) := by
  cases v with
  | header s =>
    by_cases pc : s.pc = 0x11e428
    · obtain ⟨h,a⟩ := started boot p pc
      rw [arrive,ite_eq_left pc]
      exact .active (n := 0) (prepared boot a) rfl (by rw [pc]; decide) (start_frame boot a)
    · rw [arrive,ite_eq_right pc]
      exact .before p
  | _ => exact .before p

private theorem mapped (a : Entry ram x h s) (p : drive st d f n s = some t)
    (pc : t.pc = 0x1003da) : ∃ ok, Scrub.Mapped (machine t) 0x1003da ok (Scrub.cost ok) := by
  cases a.observed p (.inl pc) with
  | refused _ _ r => exact ⟨_,r.map.toMapped⟩
  | stop _ _ r _ => exact ⟨_,r.map.toMapped⟩
  | search _ _ q _ => rw [q] at pc; contradiction

theorem handing (a : Entry ram x h s) (p : drive st d f n s = some t)
    (r : Enroll.Fabric.Fixed x t) : Reached x ie st d f (hand ie t) := by
  unfold hand
  split
  · next pc =>
      apply Reached.scrub r
      rw [pc]
      exact ⟨mapped a p pc,0,rfl⟩
  · next pc => exact .active a p pc r

theorem Reached.next {v u} (a : Reached x ie st d f v) (boot : Startup.Run ram cpu plan x)
    (r : stepAt x ie st d f v = some u) : Reached x ie st d f u := by
  cases a with
  | @before n v path =>
    rw [stepAt] at r
    obtain ⟨t,e,rfl⟩ := Option.map_eq_some_iff.mp r
    apply arriving (n := n+1) boot
    unfold Enroll.launch at path ⊢
    rw [Enroll.runAt_add,path]
    change Enroll.runAt x ie st d 1 v = _
    rw [Enroll.runAt,e]
    rfl
  | @active m h s n t live path _ keep =>
    rw [stepAt] at r
    obtain ⟨v,e,rfl⟩ := Option.map_eq_some_iff.mp r
    have after : drive st d f (n+1) s = some v := by
      rw [drive_add,path]
      change drive _ _ _ 1 t = _
      rw [drive,e]
      rfl
    obtain ⟨w,head,tail⟩ := (live.path after).cut n (Nat.le_succ n)
    obtain rfl := Option.some.inj (head.run.symm.trans path)
    exact handing live after (fixed keep tail)
  | scrub keep part =>
    rw [stepAt] at r
    obtain ⟨_,one,rfl⟩ := Option.map_eq_some_iff.mp r
    exact .scrub keep (part.next one)

theorem reached {v} (boot : Startup.Run ram cpu plan x)
    (path : launch x ie st d f n = some v) : Reached x ie st d f v := by
  induction n generalizing v with
  | zero =>
    change some (beginAt x) = some v at path
    cases path
    exact .before (n := 0) rfl
  | succ n ih =>
    unfold launch at path
    rw [runAt_add] at path
    obtain ⟨u,p,q⟩ := Option.bind_eq_some_iff.mp path
    have one : stepAt x ie st d f u = some v := by
      rw [runAt] at q
      cases e : stepAt x ie st d f u <;> rw [e] at q
      · contradiction
      · exact q
    exact (ih p).next boot one

#print axioms handing
#print axioms Reached.next
#print axioms reached

end FormLang.Architecture.ServiceResidentWitnessElf.Done.Bus
