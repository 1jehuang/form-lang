import FormLang.Architecture.ServiceResidentDeclineExposure
import FormLang.Architecture.ServiceResidentDoneExact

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

/-- A refusal may take 9 more CPU steps to RET and 20523 to finish the
mapped exit. Device pulses consume no CPU quota and stay in order. -/
structure Released (ram : BootByteWalk.Bytes) (x : XSt) (ie : Bool) (st d : Status)
    (f : Mask.Supply) (q r : List Pulse) (u v : S) : Prop where
  accepted : ∀ l, decline x ie st d f q r l ≠ none ↔ ticks l ≤ 20532
  first : ∀ l, (∃ w rs, decline x ie st d f q r l = some (w,rs) ∧ Done.Terminal w) ↔
    ticks l = 20532
  prefixRun : ∀ l, ticks l ≤ 20532 → ∃ t w rs,
    decline x ie st d f q r l = some (w,rs) ∧ Exposure ram x (q++r++l) t w rs ∧
    Done.runAt x ie st d f (ticks l) (Done.hand ie u) = some t ∧
    Done.runAt x ie st d f (20532-ticks l) t = some (.scrub v (Done.last v false)) ∧
    (ticks l < 20532 → ¬ Done.Terminal w)
  finish : ∀ l, ticks l = 20532 → let z := Nonce.Shared.traffic x (q++r++l)
    let w := Done.Bus.install z.1 (.scrub v (Done.last v false))
    decline x ie st d f q r l = some (w,z.2) ∧
    Done.Bus.memory w = wipe resident z.1 ∧ Cleared (Done.Bus.memory w) ∧
    Done.Bus.output x w = some (0xf4,Scrub.codeFor false)

variable {ram cpu plan x ie h st d f q r s k u v}

theorem released (a : Rejected ram x h st d s k u v) (boot : Startup.Run ram cpu plan x)
    (fx : Enroll.Fabric.Fixed x s) (seg : Segment ram x ie st d f q k s u)
    (time : ticks r = k) : Released ram x ie st d f q r u v := by
  have factor := a.project boot fx seg time
  obtain ⟨run,halt⟩ := cleanup (a.endAt f) ie
  obtain ⟨first,past,cuts⟩ := Done.first run halt
  have terminal (l : List Pulse) (eq : ticks l = 20532) :
      decline x ie st d f q r l = some (Done.Bus.merge (Nonce.Shared.traffic x (q++r++l))
        (.scrub v (Done.last v false))) := by
    rw [factor,eq,run]; rfl
  refine ⟨?_,?_,?_,fun l eq => ⟨terminal l eq,erased boot (a.endAt f) (a.fixed fx).2 _⟩⟩
  · intro l
    rw [factor]
    by_cases le : ticks l ≤ 20532
    · obtain ⟨t,p,_⟩ := cuts _ le
      rw [p]
      exact iff_of_true (by simp) le
    · rw [past _ (by omega)]
      exact iff_of_false (by simp) le
  · intro l
    constructor
    · rintro ⟨w,rs,path,done⟩
      rw [factor] at path
      obtain ⟨t,p,eq⟩ := Option.map_eq_some_iff.mp path
      rw [← (Prod.mk.inj eq).1] at done
      exact (first _).mp ⟨t,p,(Done.Bus.terminal _ _).mp done⟩
    · intro eq
      exact ⟨_,_,terminal l eq,(Done.Bus.terminal _ _).mpr halt⟩
  · intro l le
    obtain ⟨t,p,rest,early⟩ := cuts _ le
    refine ⟨t,_,_,?_,expose a boot fx p (q++r++l),p,rest,fun lt done =>
      early lt ((Done.Bus.terminal _ _).mp done)⟩
    rw [factor,p]; rfl

#print axioms released

end FormLang.Architecture.ServiceResidentWitnessElf.Submit
