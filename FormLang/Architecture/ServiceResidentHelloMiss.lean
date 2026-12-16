import FormLang.Architecture.ServiceResidentHelloSense

namespace FormLang.Architecture.ServiceResidentWitnessElf.Hello
open ServicePilotWirePoll (Status)

variable {m : Prime.Mem} {st : Status} {i k : Nat}

private theorem before_dec (t : Text m) (a : List UInt8) (k ax dx : Nat) (z : Bool)
    (clean : st i &&& 0x1e = 0) (quiet : st i &&& 0x20 = 0) :
    run m st 6 (polling a i k ax dx z) =
      some ⟨0x11e1f4,0x11b018,sampled ax (st i),k,0x3fd,0x1007c0+a.length,true,i+1,a⟩ := by
  have r := sample t st a i k ax dx z
  rw [clean, show ((0 : UInt8) == 0) = true by rfl] at r
  refine join (k := 2) r ?_
  refine fire (at_11e1f0 t) rfl (by decide) rfl ?_
  refine fire (at_11e1f2 t) rfl (by decide) rfl ?_
  simp only [run, act, sensed, low, quiet]
  rfl

theorem miss (t : Text m) (a : List UInt8) (ax dx : Nat) (z : Bool)
    (valid : 1 < k ∧ k ≤ 1000000) (clean : st i &&& 0x1e = 0) (quiet : st i &&& 0x20 = 0) :
    run m st 8 (polling a i k ax dx z) =
      some (polling a (i+1) (k-1) (sampled ax (st i)) 0x3fd false) := by
  refine join (k := 2) (before_dec t a k ax dx z clean quiet) ?_
  refine fire (at_11e1f4 t) rfl (by decide) rfl ?_
  refine fire (at_11e1f7 t) rfl (by decide) rfl ?_
  have dec : (k+2^32-1) % 2^32 = k-1 := by omega
  have nz : k-1 ≠ 0 := by omega
  simp only [run, act, dec, beq_eq_false_iff_ne.mpr nz]
  rfl

theorem exhaust (t : Text m) (a : List UInt8) (ax dx : Nat) (z : Bool)
    (clean : st i &&& 0x1e = 0) (quiet : st i &&& 0x20 = 0) :
    run m st 10 (polling a i 1 ax dx z) = some (failed a (i+1) 0) := by
  refine join (k := 4) (before_dec t a 1 ax dx z clean quiet) ?_
  refine fire (at_11e1f4 t) rfl (by decide) rfl ?_
  refine fire (at_11e1f7 t) rfl (by decide) rfl ?_
  simp only [act, show (1+2^32-1) % 2^32 = (0 : Nat) by decide]
  exact fail_ret t st a (i+1) 0 (sampled ax (st i)) true

#print axioms miss
#print axioms exhaust
end FormLang.Architecture.ServiceResidentWitnessElf.Hello
