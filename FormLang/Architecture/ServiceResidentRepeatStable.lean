import FormLang.Architecture.ServiceResidentRepeatExact
import FormLang.Architecture.ServiceResidentRepeatLeg
import FormLang.Architecture.ServiceResidentRepeatEpilogue

namespace FormLang.Architecture.ServiceResidentWitnessElf.Repeat
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Packet (Code)
open Sys.KService (Bank)
open Sys.KResident (Header Batch Entry State play Store play_history)
open Sys.KReady.Progress (Call Round Drain drain_play maskFlag)
open ServicePilotRecurring (counter)
open ServicePilotLiveDecode (bytes)

private inductive Front : Phase → Prop where
  | scan (io p) : Front (.scan io p)
  | issue (io p) : Front (.issue io p)

private theorem trapped {x ie u w g n p io t}
    (h : drive x ie u w g n (.failed p) = some (.issue io t)) : False := by
  induction n generalizing p with
  | zero => rw [drive] at h; cases h
  | succ n ih =>
    rw [drive,tick] at h
    cases e : Refusal.step x ie u w g p with
    | none => rw [e] at h; contradiction
    | some r => rw [e] at h; exact ih (p := r) h

private theorem frontCut {x ie u w g n p io t k} (start : Front p)
    (h : drive x ie u w g n p = some (.issue io t)) (le : k ≤ n)
    (st d : Status) (g' : Mask.Supply) :
    drive x ie st d g' k p = drive x ie u w g k p := by
  induction k generalizing n p with
  | zero => rfl
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      have same : tick x ie st d g' p = tick x ie u w g p := by cases start <;> rfl
      rw [drive,drive,same]
      rw [drive] at h
      cases e : tick x ie u w g p with
      | none => rfl
      | some r =>
        rw [e] at h
        change drive x ie u w g n r = some (.issue io t) at h
        refine ih (n := n) ?_ h (Nat.le_of_succ_le_succ le)
        cases start with
        | scan a b =>
          rw [tick] at e
          obtain ⟨z,_,rfl⟩ := Option.map_eq_some_iff.mp e
          unfold route
          split
          · split <;> constructor
          · constructor
        | issue a b =>
          rw [tick] at e
          obtain ⟨z,_,rfl⟩ := Option.map_eq_some_iff.mp e
          unfold branch at h ⊢; split at h <;> rename_i c
          · exact (trapped h).elim
          · rw [ite_eq_right c]; constructor

private theorem recoveryCut {x y u w i r out v} (c : Code y.m.mem)
    (a : Refusal.Recovery x y u w i r out v) (ie : Bool) (g : Mask.Supply)
    (st d : Status) (g' : Mask.Supply) (k : Nat) (le : k ≤ 20534) :
    let p := Phase.failed (.fault i r out ⟨0x11e77c,y⟩)
    drive x ie st d g' k p = drive x ie u w g k p := by
  intro p
  by_cases lo : k < 2
  · cases k with
    | zero => rfl
    | succ k => rw [show k = 0 by omega]; rfl
  by_cases hi : k ≤ 11
  · obtain ⟨t,_,_,_,_,run⟩ := epilogue c a ie (k-2) (by omega)
    rw [show 2+(k-2) = k by omega] at run
    exact (failed (run st d g')).trans (failed (run u w g)).symm
  obtain ⟨z,ran,_,_⟩ := (a.map.steps ie).cuts (k-11) (by omega)
  have run (s b : Status) (f : Mask.Supply) :
      drive x ie s b f k p = some (.failed (.post (.scrub v z))) := by
    have body : Done.Flow s b f 9 _ v := .cpu (.cpu (a.again s b).body)
    apply failed
    conv => lhs; arg 6; rw [show k = 2+9+(k-11) by omega]
    refine Refusal.link (Refusal.link (Refusal.back a.edge x ie s b f i r out)
      (Refusal.post (Done.active_run body.run))) (Refusal.post ?_)
    simp only [Done.hand, a.saved.pc, ite_true, Done.scrub_run, ran, Option.map_some]
  exact (run st d g').trans (run u w g).symm

private theorem tailCut {ram x f nonce i count bank v sel e last xs u w n t}
    (a : Decision ram x f nonce i count bank v sel e last xs u w n t)
    (ie : Bool) (g : Mask.Supply) (st d : Status) (g' : Mask.Supply) (k : Nat) (le : k ≤ n) :
    let p := Phase.issue (channels v) (Packet.entry sel)
    drive x ie st d g' k p = drive x ie u w g k p := by
  intro p
  have path := (a.execute ie u w g).1
  cases a with
  | ready => exact frontCut (.issue _ _) path le st d g'
  | exhausted _ _ overflow recov _ _ =>
    by_cases lo : k < 2
    · cases k with
      | zero => rfl
      | succ k => rw [show k = 0 by omega]; rfl
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt lo)
    have guard (s b : Status) (irq : Mask.Supply) : drive x ie s b irq 2 p =
        some (.failed (.fault v.reads v.rx v.sent ⟨0x11e77c,last⟩)) :=
      packet overflow.guard x ie s b irq (channels v)
    rw [drive_add,drive_add,guard,guard]
    exact recoveryCut overflow.armed.code recov ie g st d g' m (by omega)

/-- A cut after CALL can resume under independent future device supplies. -/
theorem Leg.stable {ram origin h i count bank s u w b j y v f o}
    (a : Leg ram origin h i count bank s u w b j y v f o) (ie : Bool) (irq : Mask.Supply)
    {k q} (run : drive origin ie u w irq k (enter v) = some q)
    (st d : Status) (irq' : Mask.Supply) :
    drive origin ie st d irq' k (enter v) = some q ∧
    drive origin ie st d irq' (o.span-k) q = some o.finish := by
  have front (s b : Status) (g : Mask.Supply) : drive origin ie s b g o.scan (enter v) =
      some (.issue (channels v) (Packet.entry o.sel)) := locate a.loaded a.pick ie s b g
  have eq : drive origin ie st d irq' k (enter v) = drive origin ie u w irq k (enter v) := by
    by_cases le : k ≤ o.scan
    · exact frontCut (.scan _ _) (front u w irq) le st d irq'
    obtain ⟨path,out⟩ := a.execute ie u w irq
    have bound := (exact_time path out k).1.mp (by rw [run]; exact nofun)
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge le)
    rw [drive_add,drive_add,front,front]
    exact tailCut a.decision ie irq st d irq' m (Nat.le_of_add_le_add_left bound)
  obtain ⟨path,out⟩ := a.execute ie st d irq'
  exact ⟨eq.trans run,(exact_time path out k).2.2 q (eq.trans run)⟩

#print axioms Leg.stable
end FormLang.Architecture.ServiceResidentWitnessElf.Repeat
