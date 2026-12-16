import FormLang.Architecture.ServiceResidentSubmitSequence
import FormLang.Architecture.ServiceResidentSubmitCut
import FormLang.Architecture.ServiceResidentSubmitPure

namespace FormLang.Architecture.ServiceResidentWitnessElf.Submit
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident hiding store
open Enroll (S Core machine point)
open ServiceResidentPacked (store write base place)

open ServiceResidentWipe ServiceResidentBus
open Enroll.Fabric (overlay)
open ServiceResident.Grant (offered Verified)
open Traffic (Walk receive)
open Sys.KResident.Review (Book)

/-- All second-phase cuts, including zero CPU pulses and interleaved
page walks. The first phase has already reached the live search branch. -/
structure Segment (ram : BootByteWalk.Bytes) (x : XSt) (ie : Bool) (st d : Status)
    (f : Mask.Supply) (q : List Pulse) (k : Nat) (s t : S) : Prop where
  resume : Limit st d k s t (Nonce.Shared.traffic x q).1
  project : ∀ r, execute x ie st d f q r =
    (run st d (ticks r) s).map (merge (Nonce.Shared.traffic x (q++r)))
  accepted : ∀ r, execute x ie st d f q r ≠ none ↔ ticks r ≤ k
  partialRun : ∀ r, ticks r ≤ k → ∃ u,
    Trail st d (ticks r) s u ∧ Trail st d (k-ticks r) u t ∧
    let z := Nonce.Shared.traffic x (q++r)
    execute x ie st d f q r = some (merge z u) ∧ Cut ram x (q++r) u (overlay z.1 u) z.2
  finish : ∀ r, ticks r = k → let z := Nonce.Shared.traffic x (q++r)
    execute x ie st d f q r = some (merge z t) ∧ Cut ram x (q++r) t (overlay z.1 t) z.2

theorem segment {ram cpu plan x ie st d f n s q k t} (boot : Startup.Run ram cpu plan x)
    (a : Done.Bus.Limit x ie st d f n (.active s)) (time : ticks q = n)
    (pc : s.pc = 0x11e4c0) (w : Window st d k s t) : Segment ram x ie st d f q k s t := by
  have fixed := (starting boot a.trace.actual).2
  have proj := sequence boot a time pc w
  refine ⟨limit w (Enroll.Fabric.traffic_ready boot q), proj, ?_, ?_, ?_⟩
  · intro r
    rw [proj]
    by_cases le : ticks r ≤ k
    · obtain ⟨u,h,_⟩ := w.cuts _ le
      rw [h]
      exact iff_of_true (by simp) le
    · rw [w.past _ (Nat.lt_of_not_ge le)]
      exact iff_of_false (fun no => no rfl) le
  · intro r le
    obtain ⟨u,h,left,right,_⟩ := w.cuts _ le
    refine ⟨u,left,right,?_,cut boot (left.fixed fixed) (q++r)⟩
    rw [proj,h]; rfl
  · intro r eq
    refine ⟨?_,cut boot (w.path.fixed fixed) (q++r)⟩
    rw [proj,eq,w.path.run]; rfl

#print axioms segment

end FormLang.Architecture.ServiceResidentWitnessElf.Submit
