import FormLang.Architecture.ServiceResidentSubmitRun

namespace FormLang.Architecture.ServiceResidentWitnessElf.Submit
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident hiding store
open Enroll (S Core machine point)
open ServiceResidentPacked (store write base place)

variable {st d : Status} {c : Core} {i cx : Nat}

/-- Receive the low length byte, store it and jump to the high-byte poll. -/
theorem low (t : Text c.base.m.mem) (data : c.r12 = 0x3f8)
    (lo : 0x11c103 ≤ c.di) (hi : c.di < 0x11d1f0) :
    At st d 5 c 0x11e784 i cx
      {c with base := store c.base (c.di-2) (d c.rx), rx := c.rx+1, si := 1000000}
      0x11e7a5 i cx := by
  have addr : before c.di 2 = c.di-2 := by unfold before; omega
  have span : row (c.di-2) := by unfold row; omega
  have live := t.byte span.1 span.2 (d c.rx)
  intro ax dx z f
  refine ⟨Hello.sampled ax (d c.rx),0x3f8,z,f,?_⟩
  refine logStep (at_11e784 t) rfl (by unfold site; decide) rfl trivial ?_
  change Trail st d 4 (point c 0x11e787 i ax cx (c.r12 % 2^32) z f) _
  rw [show c.r12 % 2^32 = 0x3f8 by rw [data]]
  refine logStep (at_11e787 t) rfl (by unfold site; decide) rfl trivial ?_
  refine logStep (at_11e788 t) rfl (by unfold site; decide) rfl trivial ?_
  refine logStep (at_11e78d t) rfl (by unfold site; decide) rfl ?_ ?_
  · change row (before c.di 2)
    rwa [addr]
  change Trail st d 1 (point {c with
    base := store c.base (before c.di 2) (Hello.sampled ax (d c.rx)).toUInt8,
    rx := c.rx+1, si := 1000000} 0x11e790 i (Hello.sampled ax (d c.rx)) cx 0x3f8 z f) _
  rw [addr, Hello.low]
  exact logStep (at_11e790 live) rfl (by unfold site; decide) rfl trivial rfl

#print axioms low

end FormLang.Architecture.ServiceResidentWitnessElf.Submit
