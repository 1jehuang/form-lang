import FormLang.Architecture.ServiceResidentEchoOutcome

namespace FormLang.Architecture.ServiceResidentWitnessElf.Echo
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)

private theorem update_le (m w : Nat) : update m w ≤ m := by
  unfold update
  refine Nat.le_trans (Nat.add_le_add_left Nat.and_le_left _) ?_
  rw [Nat.mul_comm, Nat.div_add_mod]; exact Nat.le_refl _

private def bounded (m : Nat) (t : S) := t.mask ≤ m

private theorem bounded_mk {m x sp bp si di r12 mask out pc i r ax cx dx zf}
    (h : mask ≤ m) : bounded m ⟨⟨x,sp,bp,si,di,r12,mask,out⟩,pc,i,r,ax,cx,dx,zf⟩ := h

private theorem act_le (st d : Status) (op : Op) (k : Nat) (s : S) :
    (act st d op k s).mask ≤ s.mask := by
  change bounded s.mask (act st d op k s)
  cases op
  case input => dsimp only [act, readPort]; split <;> exact Nat.le_refl _
  case je | jne => dsimp only [act]; split <;> exact Nat.le_refl _
  all_goals apply bounded_mk
  case remove => exact update_le _ _
  all_goals exact Nat.le_refl _

theorem Trail.mask_le {st d n s t} (p : Trail st d n s t) : t.mask ≤ s.mask := by
  induction n generalizing s with
  | zero => rw [show s = t from p]; exact Nat.le_refl _
  | succ n ih =>
    obtain ⟨_, u, h, rest⟩ := p
    refine Nat.le_trans (ih rest) ?_
    unfold step at h
    split at h
    · contradiction
    cases hf : fetch s.base.m.mem s.pc with
    | none => rw [hf] at h; contradiction
    | some pair =>
      obtain ⟨op, k⟩ := pair
      rw [hf] at h
      by_cases hp : port s op = true
      · simp [hp] at h
        rw [← h]
        exact act_le st d op k s
      · simp [hp] at h

theorem Outcome.unchanged {v st d i r out j l n t k b}
    (a : Outcome v st d i r out j l false n t)
    (p : run st d k (initial v i r out) = some b) : b.mask = v.r 13 := by
  obtain ⟨pre, post⟩ := (a.first k).2.2 b p
  refine Nat.le_antisymm pre.mask_le ?_
  rw [← (show t.mask = v.r 13 from a.mask)]
  exact post.mask_le

#print axioms Trail.mask_le
#print axioms Outcome.unchanged

end FormLang.Architecture.ServiceResidentWitnessElf.Echo
