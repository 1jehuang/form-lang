import FormLang.Architecture.ServiceResidentDeclineSequence
import FormLang.Architecture.ServiceResidentDeclineObserve
import FormLang.Architecture.ServiceResidentSubmitCompare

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

private theorem scrubSame {x ie st d f alt data g} (l : List Pulse) (s : S) (w) :
    Done.Bus.run x ie alt data g l (.scrub s w) = Done.Bus.run x ie st d f l (.scrub s w) := by
  induction l generalizing s w with
  | nil => rfl
  | cons p l ih =>
    cases p with
    | io e => simp only [Done.Bus.run, Done.Bus.install, ih]
    | cpu =>
      simp only [Done.Bus.run, Done.stepAt]
      generalize Scrub.step _ _ w = z
      cases z with
      | none => rfl
      | some t => exact ih s t

private theorem returnSame {x ie st d f alt data g n s v} (path : Mask.Trail st d n s v)
    (pc : v.pc = 0x1003da) (A : ∀ i, i < v.reads → alt i = st i)
    (B : ∀ i, i < v.rx → data i = d i) (l : List Pulse) (m : BootByteWalk.Bytes) :
    Done.Bus.run x ie alt data g l (Done.Bus.install m (Done.hand ie s)) =
    Done.Bus.run x ie st d f l (Done.Bus.install m (Done.hand ie s)) := by
  induction l generalizing s n m with
  | nil => rfl
  | cons p l ih =>
    cases p with
    | io e => simp only [Done.Bus.run, Done.Bus.twice, ih path]
    | cpu =>
      cases n with
      | zero =>
        rw [show s = v from path]
        simp only [Done.hand, pc, ite_true, Done.Bus.install, scrubSame (st := st) (d := d) (f := f)]
      | succ n =>
        obtain ⟨a,u,step,rest⟩ := path
        have one : Mask.Trail st d 1 s u := ⟨a,u,step,rfl⟩
        obtain ⟨i,j,_⟩ := Mask.run_effect (Mask.Trail.run rest)
        have e := (Mask.run_effect one.run).2.2.2 alt data
          (fun q _ k => A q (Nat.lt_of_lt_of_le k i)) (fun q _ k => B q (Nat.lt_of_lt_of_le k j))
        have same : Mask.step alt data s = some u := by
          rw [Mask.run] at e
          cases hs : Mask.step alt data s <;> rw [hs] at e
          · contradiction
          · exact e
        have lo := a.lo
        have hi := a.hi
        have off : ¬Done.Site s.pc := by unfold Done.Site; omega
        have call : s.pc ≠ 0x1005f9 := by omega
        have hand : Done.hand ie s = .active s := by
          simp only [Done.hand, ite_eq_right (show s.pc ≠ 0x1003da by omega)]
        rw [hand, Done.Bus.run, Done.Bus.run]
        simp only [Done.Bus.install, Done.stepAt, Done.tick, show (overlay m s).pc = s.pc from rfl,
          ite_eq_right off, Mask.advance, ite_eq_right call, Done.Bus.mask_step a, step, same,
          Option.map_some, Done.Bus.hand_install]
        exact ih rest m

/-- In the fixed 64-bit projection, no later IRQ samples are needed after launch. -/
theorem unchanged {ram cpu plan x ie st d f q r s h k u v}
    (boot : Startup.Run ram cpu plan x)
    (launch : Done.launch x ie st d f (ticks q) = some (.active s)) (pc : s.pc = 0x11e4c0)
    (a : Rejected ram x h st d s k u v) (time : ticks r = k) (l : List Pulse)
    (alt data : Status) (g : Mask.Supply) (A : ∀ i, i < u.reads → alt i = st i)
    (B : ∀ i, i < u.rx → data i = d i) (C : ∀ i, i ≤ s.reads → g i = f i) :
    decline x ie alt data g q r l = decline x ie st d f q r l := by
  obtain ⟨i,j,_⟩ := run_effect a.path.path.run
  have start : Done.launch x ie alt data g (ticks q) = some (.active s) :=
    (Done.stable launch).2.2 alt data g (fun n z => A n (Nat.lt_of_lt_of_le z i))
      (fun n z => B n (Nat.lt_of_lt_of_le z j)) C
  have seg := segment boot (Done.Bus.limit boot (Done.finished launch pc)) rfl pc a.path (q := q)
  have finish := (seg.finish r time).1
  have mix := seg.causal a.path boot finish alt data (fun n _ => A n) (fun n _ => B n)
  have eq : execute x ie alt data g q r = execute x ie st d f q r := by
    unfold execute
    rw [Done.Bus.factor boot, Done.Bus.factor boot ie st, start, launch]
    simp only [Option.map_some, Done.Bus.merge, Done.Bus.install, Option.bind_eq_bind,
      Option.bind_some, mix]
  have ret := returnSame (x := x) (ie := ie) (g := g) (f := f) a.ret a.back.pc
    (alt := alt) (data := data) (by rw [a.ports.1]; exact A) (by rw [a.ports.2.1]; exact B)
    l (Nonce.Shared.traffic x (q++r)).1
  unfold decline
  rw [eq, finish]
  simp only [merge, Option.bind_eq_bind, Option.bind_some, Done.Bus.hand_install, ret]

#print axioms unchanged
end FormLang.Architecture.ServiceResidentWitnessElf.Submit
