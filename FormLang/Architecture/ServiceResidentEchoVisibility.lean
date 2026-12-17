import FormLang.Architecture.ServiceResidentEchoSpine
import FormLang.Architecture.ServiceResidentEchoMonotone
import FormLang.Architecture.ServiceResidentEchoAnd

namespace FormLang.Architecture.ServiceResidentWitnessElf.Echo
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)
variable {v st d i r out j l n t}

/-- The permit changes at the AND, not at the compare or the jump. Both
input cursors have reached their final values at this point. -/
theorem Outcome.last (a : Outcome v st d i r out j l true n t) (h : Ready (source v out)) :
    ∃ u z, Trail st d (n-2) (initial v i r out) u ∧ u.pc = 0x11eafb ∧ u.mask = v.r 13 ∧
      u.reads = j ∧ u.rx = l ∧ Trail st d (n-1) (initial v i r out) z ∧
      z.pc = 0x11eaff ∧ z.mask = t.mask ∧ z.reads = j ∧ z.rx = l := by
  obtain ⟨c,m,s,ready,owner,mask,time⟩ := a.plan.checked h
  simp only [↓reduceIte] at s time
  obtain ⟨pre,post⟩ := removing (st:=st) (d:=d) (i:=j) (r:=l) ready.text
  obtain ⟨_,_,_,_,left⟩ := (s.join pre) (v.r 0) (v.r 1) (v.r 2) v.zf
  obtain ⟨_,_,_,_,right⟩ := (s.join post) (v.r 0) (v.r 1) (v.r 2) v.zf
  have updated : (cleared c).mask = t.mask := by
    rw [a.mask,ite_eq_left rfl]; simp only [cleared,mask,owner]
  rw [show n-2 = m+4 by omega,show n-1 = m+5 by omega]
  exact ⟨_,_,left,rfl,mask,rfl,rfl,right,rfl,updated,rfl,rfl⟩

private theorem same {s b u k m} (a : Trail st d m s u) (eq : u.mask = s.mask)
    (p : run st d k s = some b) (le : k ≤ m) : b.mask = s.mask := by
  obtain ⟨y,left,right⟩ := a.cut le
  cases Option.some.inj (p.symm.trans left.run)
  exact Nat.le_antisymm left.mask_le (eq ▸ right.mask_le)

/-- Every successful prefix, including the branch predecessor. A refusal
has no transient clear at any length (see Outcome.unchanged). -/
theorem Outcome.visible {k b} (a : Outcome v st d i r out j l true n t)
    (h : Ready (source v out)) (p : run st d k (initial v i r out) = some b) :
    b.mask = if k+1 < n then v.r 13 else t.mask := by
  obtain ⟨u,z,left,_,old,_,_,right,_,new,_⟩ := a.last h
  have le := (a.first k).1.mp (by rw [p]; exact nofun)
  split
  · exact same left old p (by omega)
  · by_cases eq : k = n
    · subst k; rw [Option.some.inj (p.symm.trans a.path.run)]
    · rw [show k = n-1 by omega] at p
      rw [Option.some.inj (p.symm.trans right.run), new]

#print axioms Outcome.last
#print axioms Outcome.visible

end FormLang.Architecture.ServiceResidentWitnessElf.Echo
