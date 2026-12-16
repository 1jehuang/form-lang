import FormLang.Architecture.ServiceResidentSubmitRun

namespace FormLang.Architecture.ServiceResidentWitnessElf.Submit
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident hiding store
open Enroll (S Core machine point)
open ServiceResidentPacked (store write base place)

local instance (pc : Nat) : Decidable (site pc) := by unfold site; infer_instance

variable {st d : Status} {c : Core} {i cx : Nat}

/-- The tag and the shadow word are separate publications. In particular
the latter is not advanced at any partial length or payload cut. -/
theorem publish (t : Text c.base.m.mem) (lo : 0x11c103 ≤ c.di) (hi : c.di < 0x11d1f0)
    (a : 0x600400 ≤ c.r10) (b : c.r10 < 0x600600) (align : c.r10 % 32 = 0) :
    At st d 2 c 0x11e51e i cx
      {c with base := (store c.base (c.di-3) 1).setM c.r10 1} 0x11e529 i cx := by
  have prev : before c.di 3 = c.di-3 := by unfold before; omega
  have range : row (c.di-3) := by unfold row; omega
  have ok := t.byte range.1 range.2 1
  intro ax dx z f
  refine ⟨ax,dx,z,f,logStep (at_11e51e t) rfl (by decide) rfl ?_ ?_⟩
  · change row (before c.di 3)
    rwa [prev]
  · change Trail st d 1 (point {c with base := store c.base (before c.di 3) 1} 0x11e522 i ax cx dx z f) _
    rw [prev]
    exact logStep (at_11e522 ok) rfl (by decide) rfl ⟨a,b,align⟩ rfl

/-- Exact loop strides: 271 packed bytes and one 32-byte GP record. -/
def bump (c : Core) : Core := {c with r9 := c.r9+1, r10 := c.r10+32, di := c.di+271}

theorem advance (t : Text c.base.m.mem) (owner : c.r9 < 16)
    (ptr : c.di < 0x11d1f0) (flag : c.r10 < 0x600600) :
    At st d 5 c 0x11e529 i cx (bump c) (if c.r9+1 = 16 then 0x11e53e else 0x11e4ce) i cx := by
  intro ax dx z f
  refine ⟨ax,dx,c.r9+1 == 16,decide (c.r9+1 < 16),?_⟩
  refine logStep (at_11e529 t) rfl (by decide) rfl trivial ?_
  refine logStep (at_11e52d t) rfl (by decide) rfl trivial ?_
  refine logStep (at_11e531 t) rfl (by decide) rfl trivial ?_
  refine logStep (at_11e538 t) rfl (by decide) rfl trivial ?_
  refine logStep (at_11e53c t) rfl (by decide) rfl trivial ?_
  have h1 : (c.r9+1)%2^32 = c.r9+1 := Nat.mod_eq_of_lt (by omega)
  have h2 : (c.r10+32)%2^64 = c.r10+32 := Nat.mod_eq_of_lt (by omega)
  have h3 : (c.di+271)%2^64 = c.di+271 := Nat.mod_eq_of_lt (by omega)
  simp only [Trail,act,point,bump,h1,h2,h3,beq_iff_eq]
  split <;> rfl

#print axioms publish
#print axioms advance

end FormLang.Architecture.ServiceResidentWitnessElf.Submit
