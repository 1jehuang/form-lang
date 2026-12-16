import FormLang.Architecture.ServiceResidentDeclineReleased
import FormLang.Architecture.ServiceResidentDeclineClock
import FormLang.Architecture.ServiceResidentDeclineAppend
import FormLang.Architecture.ServiceResidentDeclineCausal
import FormLang.Architecture.ServiceResidentDeclineUnique
import FormLang.Architecture.ServiceResidentDeclineTags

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

variable {ram cpu plan x ie st d f q r l s h k u v}

/-- Passing the split point twice or scheduling the cleanup too early is
not an alternative run. After OUT, device-only suffixes remain possible. -/
structure Refused (ram : BootByteWalk.Bytes) (x : XSt) (ie : Bool) (st d : Status)
    (f : Mask.Supply) (q : List Pulse) (s : S) (h : Header) (k : Nat) (u v : S) : Prop where
  reject : Rejected ram x h st d s k u v
  read : Segment ram x ie st d f q k s u
  budget : ticks q + k + 20532 ≤ 8*s.reads + 34560094060
  enabled : ∀ r l, decline x ie st d f q r l ≠ none ↔ ticks r = k ∧ ticks l ≤ 20532
  first : ∀ r l, (∃ w rs, decline x ie st d f q r l = some (w,rs) ∧ Done.Terminal w) ↔
    ticks r = k ∧ ticks l = 20532
  cleanup : ∀ r, ticks r = k → Released ram x ie st d f q r u v
  replay : ∀ r, ticks r = k → ∀ l alt data g,
    (∀ i, i < u.reads → alt i = st i) → (∀ i, i < u.rx → data i = d i) →
    (∀ i, i ≤ s.reads → g i = f i) → decline x ie alt data g q r l = decline x ie st d f q r l

theorem refused (boot : Startup.Run ram cpu plan x) (a : Dispatch ram x ie st d f q s h)
    (bad : Rejected ram x h st d s k u v) (seg : Segment ram x ie st d f q k s u) :
    Refused ram x ie st d f q s h k u v := by
  have endAt := fun r eq => released bad boot a.fixed seg (r := r) eq
  refine ⟨bad,seg,?_,?_,?_,endAt,fun _ eq => unchanged boot a.launch.trace.actual a.pc bad eq⟩
  · have ht := a.time.2
    have hk := bad.ticks
    omega
  · intro r l
    constructor
    · intro ok
      have eq := only bad seg r l ok
      exact ⟨eq,((endAt r eq).accepted l).mp ok⟩
    · rintro ⟨eq,le⟩
      exact ((endAt r eq).accepted l).mpr le
  · intro r l
    constructor
    · rintro ⟨w,rs,run,done⟩
      have eq := only bad seg r l (by rw [run]; simp)
      exact ⟨eq,((endAt r eq).first l).mp ⟨w,rs,run,done⟩⟩
    · rintro ⟨eq,time⟩
      exact ((endAt r eq).first l).mpr time

/-- Resume from any mixed refusal prefix, with no second packet read or boot. -/
theorem Refused.resume (a : Refused ram x ie st d f q s h k u v) {w rs}
    (run : decline x ie st d f q r l = some (w,rs)) (p : List Pulse)
    (time : ticks l + ticks p = 20532) : let z := Nonce.Shared.traffic x (q++r++(l++p))
    ∃ more, Done.Bus.run x ie st d f p w =
      some (Done.Bus.install z.1 (.scrub v (Done.last v false)),more) ∧ rs ++ more = z.2 := by
  have eq := ((a.enabled r l).mp (by rw [run]; simp)).1
  exact continued run (((a.cleanup r eq).finish (l++p) ((ticks_append l p).trans time)).1)

theorem Refused.halted (a : Refused ram x ie st d f q s h k u v) {w rs}
    (run : decline x ie st d f q r l = some (w,rs)) (done : Done.Terminal w) (p : List Pulse) :
    Done.Bus.run x ie st d f p w ≠ none ↔ ticks p = 0 := by
  have time := (a.first r l).mp ⟨_,_,run,done⟩
  constructor
  · intro ok
    have more : decline x ie st d f q r (l++p) ≠ none := by
      rw [decline_append,run]
      cases h : Done.Bus.run x ie st d f p w with
      | none => exact (ok h).elim
      | some z => cases z; simp [h]
    have b := ((a.enabled _ _).mp more).2
    rw [ticks_append] at b
    omega
  · intro zero
    obtain ⟨_,r,_⟩ := a.resume run p (by omega)
    rw [r]; simp

#print axioms refused
#print axioms Refused.resume
#print axioms Refused.halted

end FormLang.Architecture.ServiceResidentWitnessElf.Submit
