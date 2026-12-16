import FormLang.Architecture.ServiceResidentNonceRun

namespace FormLang.Architecture.ServiceResidentWitnessElf.Nonce
open Backend.X64
open ServicePilotWirePoll (Status)

def checked (x : XSt) (i ax k n : Nat) : S :=
  if n = 0 then ⟨⟨0x1003da,0x11b020,0,k,0x3f8,0x11b410,true,i,Hello.bytes⟩,x,8⟩
  else ⟨⟨0x11e265,0x11b018,ax,k,0x3f8,0x11b410,false,i,Hello.bytes⟩,x,8⟩

/-- CMP uses next RIP 0x11e263 plus signed disp32 0xffffd1a5. Only the
zero path takes JE to the shared XOR and RET. -/
theorem guard {x : XSt} (t : Text x.m.mem) (st d : Status) (i ax k : Nat) (n : Nat)
    (read : x.m.mem 0x11b408 % 2^64 = n) :
    run st d (if n = 0 then 4 else 2) {beginAt x 8 i ax k 0x3f8 true with pc := 0x11e25b} =
      some (checked x i ax k n) := by
  cases n <;> simp only [Nat.succ_ne_zero, ite_true, ite_false] <;>
    refine fire (at_11e25b t) rfl (by decide) rfl ?_ <;>
    refine fire (at_11e263 t) rfl (by decide) rfl ?_ <;>
    simp only [act, beginAt, show 0x11e25b + 8 - 0x2e5b = 0x11b408 by decide, read]
  · refine fire (at_11e203 t) rfl (by decide) rfl ?_
    refine fire (at_11e205 t) rfl (by decide) rfl ?_
    simp only [act, t.slot]
    rfl
  · rfl

#print axioms guard
end FormLang.Architecture.ServiceResidentWitnessElf.Nonce
