import FormLang.Architecture.ServiceResidentReclaimWhole

namespace FormLang.Architecture.ServiceResidentWitnessElf.Reclaim
open Backend.X64
open Dispatch.Low (Hit Stable touch)
open Gate (S)
open Packet (Code)
open ServiceResidentReset (address Stack Warm Written Scan Ready AtRet Clean)
/-- A cut inside either lifted wrapper trail cannot have touched a
staging word. Other memory cells include the CALL and answer spills. -/
private theorem wrapper {n s t k v} (a : Trail n s t) (h : Stack s.cpu)
    (le : k ≤ n) (p : drive k s = some v) (i : Nat) :
    v.cpu.m.mem (address i) = s.cpu.m.mem (address i) := by
  obtain ⟨u,left,_⟩ := a.cut le
  have eq := (left.path (x := s.cpu) h rfl (fun _ _ => rfl)).drive
  cases Option.some.inj (eq.symm.trans p)
  exact left.staging h i

theorem Reset.before {x y k v} (a : Reset x y) (le : k ≤ 5)
    (p : drive k ⟨0x11e713,x⟩ = some v) (i : Nat) :
    v.cpu.m.mem (address i) = x.m.mem (address i) :=
  wrapper (push (attached a.text) a.pre.toCallReady) a.pre.toStack le p i

/-- Remove the actual prefix of a successful execution. -/
theorem rest {a b : Nat} {s t v : S} (l : a ≤ b) (h : drive a s = some t)
    (p : drive b s = some v) : drive (b-a) t = some v := by
  induction a generalizing s b with
  | zero => cases Option.some.inj h; exact p
  | succ a ih =>
    cases b with
    | zero => omega
    | succ b =>
      rw [drive] at h p
      rw [Nat.succ_sub_succ_eq_sub]
      cases e : advance s <;> rw [e] at h p
      · contradiction
      · exact ih (Nat.le_of_succ_le_succ l) h p

theorem Reset.after {x y k v} (a : Reset x y) (le : 2841 ≤ k)
    (p : drive k ⟨0x11e713,x⟩ = some v) : Clean v.cpu := by
  obtain ⟨w,_,r,_,_,back,_,_,trail⟩ := a.phases
  have top := (a.path.observe (Or.inl rfl) p).1
  have stack := (returned a.pre r a.text).2.2.1
  intro i hi
  exact (wrapper trail stack (by omega : k - 2841 ≤ 1285) (rest le back p) i).trans (r.clean i hi)

#print axioms Reset.before
#print axioms rest
#print axioms Reset.after

end FormLang.Architecture.ServiceResidentWitnessElf.Reclaim
