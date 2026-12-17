import FormLang.Architecture.ServiceResidentNotifyOutcome

namespace FormLang.Architecture.ServiceResidentWitnessElf.Notify
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Done (attempted wrote Delivered price)
open Sys.KResident (putLE Entry)

theorem Outcome.cut {origin y count st i r out j ok ops t}
    (p : Outcome origin y count st i r out j ok ops t) {k u}
    (runU : run st k (entry y i r out) = some u) :
    k ≤ bill st i j ok ops.length ∧ u.base = y ∧ u.sp = 0x11af90 ∧ u.rx = r ∧
    i ≤ u.reads ∧ u.reads ≤ j ∧
    (∃ xs ys, u.sent = out ++ xs ∧ ops.map Traffic.Op.byte = xs ++ ys) ∧
    (k < bill st i j ok ops.length → Access u) ∧
    ∀ alt : Status, (∀ q, i ≤ q → q < u.reads → alt q = st q) →
      Trail alt k (entry y i r out) u ∧ Trail st (bill st i j ok ops.length-k) u t := by
  have le := (Notify.first p.path.run p.stop k).1.mp (by rw [runU]; nofun)
  obtain ⟨v,pre,post⟩ := p.path.cut k le
  have eq := Option.some.inj (pre.run.symm.trans runU)
  subst v
  obtain ⟨_,_,_,lo,⟨xs,hx⟩,replay⟩ := pre.effect
  obtain ⟨base,sp,rx,hi,⟨ys,hy⟩,_⟩ := post.effect
  refine ⟨le,base.symm.trans p.base,sp.symm.trans p.sp,rx.symm.trans p.rx,lo,
    p.reads ▸ hi,⟨xs,ys,hx,?_⟩,?_,fun alt h => ⟨replay alt h,post⟩⟩
  · change u.sent = out ++ xs at hx
    rw [p.sent,hx,List.append_assoc] at hy
    exact List.append_cancel_left hy
  · intro lt
    obtain ⟨d,hd⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.sub_pos_of_lt lt))
    rw [hd] at post
    exact post.1

#print axioms Outcome.cut

end FormLang.Architecture.ServiceResidentWitnessElf.Notify
