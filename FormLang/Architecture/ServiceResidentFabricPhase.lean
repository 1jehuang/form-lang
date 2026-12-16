import FormLang.Architecture.ServiceResidentFabricDefs
import FormLang.Architecture.ServiceResidentEnrollExecute
import FormLang.Architecture.ServiceResidentFrontFrame

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll.Fabric
open Backend.X64
open ServicePilotWirePoll (Status)
open ServiceResidentWipe ServiceResidentBus
open BootByteWalk (Bytes)
open Nonce.Shared (backing fill blend)

/-- The pure CPU image at a cut outside the linked write set. -/
def Fixed (x : XSt) (s : S) : Prop :=
  ∀ a, ¬Written a → Prime.image s.base.m.mem a = Prime.image x.m.mem a

/-- The unique next branch is the actual first batch PC or the mapped
refusal return site. No CPU is started again at the end of the path. -/
def EndAt (s : S) := s.pc = 0x11e428 ∨
  s.pc = 0x1003da ∧ Scrub.Mapped (machine s) 0x1003da false 20523

def Remaining (st d : Status) (s : S) := ∃ k u, Trail st d k s u ∧ EndAt u

/-- Prefix evidence on the original controller trajectory. The suffix
certificate preserves addresses even at cuts between IN and MOV. -/
inductive Reached (x : XSt) (ie : Bool) (st d : Status) : State → Prop where
  | prior {n v} : Nonce.launch x ie st d n = some v → Nonce.Reached x ie st d v →
      Reached x ie st d (.prior v)
  | header {s} : s.pc ≠ 0x1003da → Fixed x s → Remaining st d s →
      Reached x ie st d (.header s)
  | refusal {s u} : Fixed x s → Nonce.Wiping (machine s) ie u →
      Reached x ie st d (.refusal s u)

theorem Remaining.next {st d s t} (a : Remaining st d s) (r : step st d s = some t) :
    Access s ∧ Remaining st d t := by
  obtain ⟨k,v,path,done⟩ := a
  cases k with
  | zero =>
    have stop : stopped s.pc := by
      rw [show s = v from path]
      exact done.imp_right And.left
    rw [step,ite_eq_left stop] at r; contradiction
  | succ k =>
    obtain ⟨ok,u,e,p⟩ := path
    obtain rfl := Option.some.inj (e.symm.trans r)
    exact ⟨ok,k,v,p,done⟩

theorem Remaining.access {st d s} (a : Remaining st d s) (back : s.pc ≠ 0x1003da) :
    s.pc = 0x11e428 ∨ Access s := by
  obtain ⟨k,v,path,done⟩ := a
  cases k with
  | zero => rw [← show s = v from path] at done; exact .inl (done.resolve_right (fun h => back h.1))
  | succ k => exact .inr path.1

#print axioms Remaining.next
#print axioms Remaining.access

end FormLang.Architecture.ServiceResidentWitnessElf.Enroll.Fabric
