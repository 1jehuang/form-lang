import FormLang.Architecture.ServiceResidentSubmitSegment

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

private theorem atCut {ram x ie st d f q k s t r v rs}
    (a : Segment ram x ie st d f q k s t) (av : execute x ie st d f q r = some (v,rs)) :
    ∃ u, run st d (ticks r) s = some u ∧ Cut ram x (q++r) u v rs := by
  obtain ⟨u,h,_,ev,c⟩ := a.partialRun r ((a.accepted r).mp (by rw [av]; simp))
  refine ⟨u,h.run,?_⟩
  cases Option.some.inj (av.symm.trans ev)
  exact c

private theorem registers (m : BootByteWalk.Bytes) (u : S) :
    (machine (overlay m u)).m.reg = (machine u).m.reg := rfl

/-- Equal CPU time fixes the register file and reserved bytes, not device replies. -/
theorem Segment.compare {ram x ie st d f q q' k s t t' r r' v w rs zs}
    (a : Segment ram x ie st d f q k s t) (b : Segment ram x ie st d f q' k s t')
    (av : execute x ie st d f q r = some (v,rs))
    (bw : execute x ie st d f q' r' = some (w,zs)) (same : ticks r = ticks r') :
    v.pc = w.pc ∧ v.reads = w.reads ∧ v.rx = w.rx ∧ v.sent = w.sent ∧ v.ax = w.ax ∧
    (machine v).m.reg = (machine w).m.reg ∧ (∀ i, ServiceResidentWipe.Written i →
      Prime.image v.base.m.mem i = Prime.image w.base.m.mem i) := by
  obtain ⟨u,h,c⟩ := atCut a av
  obtain ⟨y,j,g⟩ := atCut b bw
  rw [same,j] at h
  cases Option.some.inj h
  refine ⟨?_,?_,?_,?_,?_,?_,fun i hi => (c.retained i hi).trans (g.retained i hi).symm⟩
  all_goals rw [c.state,g.state]
  all_goals first | rw [registers,registers] | rfl

private theorem replayPulse {st d p s u rs} (h : mixed st d [p] s = some (u,rs)) :
    s.reads ≤ u.reads ∧ s.rx ≤ u.rx ∧ ∀ alt data : Status,
      (∀ i, s.reads ≤ i → i < u.reads → alt i = st i) →
      (∀ i, s.rx ≤ i → i < u.rx → data i = d i) → mixed alt data [p] s = some (u,rs) := by
  cases p with
  | io e =>
    rw [mixed,mixed] at h
    cases h
    exact ⟨Nat.le_refl _,Nat.le_refl _,fun _ _ _ _ => rfl⟩
  | cpu =>
    rw [mixed] at h
    cases e : step st d s with
    | none => rw [e] at h; contradiction
    | some y =>
      rw [e] at h
      change some (y,[]) = some (u,rs) at h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
      have one : run st d 1 s = some y := by rw [run,e]; rfl
      obtain ⟨l,m,_,replay⟩ := run_effect one
      refine ⟨l,m,fun alt data A B => ?_⟩
      have a := replay alt data A B
      rw [run] at a
      rw [mixed]
      cases z : step alt data s with
      | none => rw [z] at a; contradiction
      | some t => rw [z] at a; cases a; rfl

private theorem replayMixed {st d r s v rs} (h : mixed st d r s = some (v,rs)) :
    s.reads ≤ v.reads ∧ s.rx ≤ v.rx ∧ ∀ alt data : Status,
      (∀ i, s.reads ≤ i → i < v.reads → alt i = st i) →
      (∀ i, s.rx ≤ i → i < v.rx → data i = d i) → mixed alt data r s = some (v,rs) := by
  induction r generalizing s rs with
  | nil => rw [mixed] at h; cases h; exact ⟨Nat.le_refl _,Nat.le_refl _,fun _ _ _ _ => rfl⟩
  | cons p r ih =>
    obtain ⟨u,l,b,left,right,rfl⟩ := mixed_split (q := [p]) (r := r) h
    obtain ⟨i,j,first⟩ := replayPulse left
    obtain ⟨k,m,rest⟩ := ih right
    refine ⟨Nat.le_trans i k,Nat.le_trans j m,fun alt data A B => ?_⟩
    rw [show p :: r = [p] ++ r from rfl,mixed_append,
      first alt data (fun n a b => A n a (Nat.lt_of_lt_of_le b k))
        (fun n a b => B n a (Nat.lt_of_lt_of_le b m))]
    simp only [Option.bind_eq_bind,Option.bind_some,
      rest alt data (fun n a => A n (Nat.le_trans i a)) (fun n a => B n (Nat.le_trans j a))]
    rfl

/-- Replay needs only the status and input samples consumed before this cut. -/
theorem Segment.causal {ram cpu plan x ie st d f q k s t r v rs}
    (a : Segment ram x ie st d f q k s t) (w : Window st d k s t)
    (boot : Startup.Run ram cpu plan x) (av : execute x ie st d f q r = some (v,rs))
    (alt data : Status) (A : ∀ i, s.reads ≤ i → i < v.reads → alt i = st i)
    (B : ∀ i, s.rx ≤ i → i < v.rx → data i = d i) :
    mixed alt data r (overlay (Nonce.Shared.traffic x q).1 s) =
      mixed st d r (overlay (Nonce.Shared.traffic x q).1 s) := by
  rw [a.project] at av
  obtain ⟨u,h,out⟩ := Option.map_eq_some_iff.mp av
  cases out
  have eq := factor w.path w.endAt (Enroll.Fabric.traffic_ready boot q) r
  rw [h,Option.map_some] at eq
  rw [eq]
  exact (replayMixed eq).2.2 alt data A B

#print axioms Segment.compare
#print axioms Segment.causal
end FormLang.Architecture.ServiceResidentWitnessElf.Submit
