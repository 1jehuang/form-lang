import FormLang.Architecture.ServiceResidentHelloRun

/-! Charge a real IN and the first test before consulting THRE. A line
error wins even when the transmitter-ready bit is also set. -/
namespace FormLang.Architecture.ServiceResidentWitnessElf.Hello
open ServicePilotWirePoll (Status)

variable {m : Prime.Mem} {st : Status} {i : Nat}

def sampled (ax : Nat) (b : UInt8) := ax / 256 * 256 + b.toNat

theorem low (ax : Nat) (b : UInt8) : (sampled ax b).toUInt8 = b := by
  simp [sampled]

def sensed (a : List UInt8) (i k ax : Nat) (clean : Bool) : S :=
  ⟨if clean then 0x11e1f0 else 0x11e203,0x11b018,ax,k,0x3fd,0x1007c0+a.length,clean,i,a⟩

theorem sample (t : Text m) (st : Status) (a : List UInt8) (i k ax dx : Nat) (z : Bool) :
    run m st 4 (polling a i k ax dx z) =
      some (sensed a (i+1) k (sampled ax (st i)) (st i &&& 0x1e == 0)) := by
  refine fire (at_11e1f9 t) rfl (by decide) rfl ?_
  refine fire (at_11e1fe t) rfl (by decide) rfl ?_
  refine fire (at_11e1ff t) rfl (by decide) rfl ?_
  refine fire (at_11e201 t) rfl (by decide) rfl ?_
  have bit := low ax (st i)
  unfold sampled at bit
  simp only [act,polling,run,sensed,bit]
  rfl

theorem hit (t : Text m) (a : List UInt8) (k ax dx : Nat) (z : Bool)
    (pass : Traffic.Ready st true i) :
    run m st 6 (polling a i k ax dx z) = some (writable a (i+1) k (sampled ax (st i))) := by
  have r := sample t st a i k ax dx z
  have ok : st i &&& 0x20 ≠ 0 := pass.2
  rw [pass.1,show ((0 : UInt8) == 0) = true by rfl] at r
  refine join (k := 2) r ?_
  refine fire (at_11e1f0 t) rfl (by decide) rfl ?_
  refine fire (at_11e1f2 t) rfl (by decide) rfl ?_
  simp only [run,act,sensed,low,beq_eq_false_iff_ne.mpr ok]
  rfl

theorem fail_ret (t : Text m) (st : Status) (a : List UInt8) (i k ax : Nat) (z : Bool) :
    run m st 2 ⟨0x11e203,0x11b018,ax,k,0x3fd,0x1007c0+a.length,z,i,a⟩ =
      some (failed a i k) := by
  refine fire (at_11e203 t) rfl (by decide) rfl ?_
  refine fire (at_11e205 t) rfl (by decide) rfl ?_
  simp only [act,run,t.slot]
  rfl

theorem error_ret (t : Text m) (a : List UInt8) (k ax dx : Nat) (z : Bool)
    (bad : st i &&& 0x1e ≠ 0) :
    run m st 6 (polling a i k ax dx z) = some (failed a (i+1) k) := by
  have r := sample t st a i k ax dx z
  rw [beq_eq_false_iff_ne.mpr bad] at r
  exact join r (fail_ret t st a _ _ (sampled ax (st i)) false)

#print axioms low
#print axioms sample
#print axioms hit
#print axioms error_ret
end FormLang.Architecture.ServiceResidentWitnessElf.Hello
