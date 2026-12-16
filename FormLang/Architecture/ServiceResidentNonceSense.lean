import FormLang.Architecture.ServiceResidentNonceRun

/-! One LSR sample drives both tests. Line errors take priority over data readiness. -/
namespace FormLang.Architecture.ServiceResidentWitnessElf.Nonce
open ServicePilotWirePoll (Status)

variable {x : Backend.X64.XSt} {st : Status} {i : Nat}

private def sensed (x : Backend.X64.XSt) (r i k ax : Nat) (good : Bool) : S :=
  ⟨⟨if good then 0x11e230 else 0x11e243,0x11b018,ax,k,0x3fd,0x11b408+r,good,i,Hello.bytes⟩,x,r⟩

private theorem sample (t : Text x.m.mem) (st d : Status) (r i k ax dx : Nat) (z : Bool) :
    run st d 4 (polling x r i k ax dx z) =
      some (sensed x r (i+1) k (Hello.sampled ax (st i)) (st i &&& 0x1e == 0)) := by
  refine fire (at_11e239 t) rfl (by decide) rfl ?_
  refine fire (at_11e23e t) rfl (by decide) rfl ?_
  refine fire (at_11e23f t) rfl (by decide) rfl ?_
  refine fire (at_11e241 t) rfl (by decide) rfl ?_
  simp only [act,polling,run,sensed,beginAt,
    show (0x3fd % 65536 == 0x3fd) = true by decide,ite_true,Hello.low]

theorem hit (t : Text x.m.mem) (d : Status) (r k ax dx : Nat) (z : Bool)
    (pass : Traffic.Ready st false i) :
    run st d 6 (polling x r i k ax dx z) = some (readable x r (i+1) k (Hello.sampled ax (st i))) := by
  have h := sample t st d r i k ax dx z
  have ok : st i &&& 1 ≠ 0 := pass.2
  rw [pass.1,show ((0 : UInt8) == 0) = true by rfl] at h
  refine join (k := 2) h ?_
  refine fire (at_11e230 t) rfl (by decide) rfl ?_
  refine fire (at_11e232 t) rfl (by decide) rfl ?_
  simp only [run,act,sensed,Hello.low,beq_eq_false_iff_ne.mpr ok]
  rfl

private theorem fail_ret (t : Text x.m.mem) (st d : Status) (r i k ax : Nat) (z : Bool) :
    run st d 2 ⟨⟨0x11e203,0x11b018,ax,k,0x3fd,0x11b408+r,z,i,Hello.bytes⟩,x,r⟩ =
      some (failed x r i k) := by
  refine fire (at_11e203 t) rfl (by decide) rfl ?_
  refine fire (at_11e205 t) rfl (by decide) rfl ?_
  simp only [act,run,t.slot]
  rfl

theorem error_ret (t : Text x.m.mem) (d : Status) (r k ax dx : Nat) (z : Bool)
    (bad : st i &&& 0x1e ≠ 0) :
    run st d 7 (polling x r i k ax dx z) = some (failed x r (i+1) k) := by
  have h := sample t st d r i k ax dx z
  rw [beq_eq_false_iff_ne.mpr bad] at h
  refine join (k := 3) h ?_
  refine fire (at_11e243 t) rfl (by decide) rfl ?_
  exact fail_ret t st d r (i+1) k (Hello.sampled ax (st i)) false

private theorem before_dec (t : Text x.m.mem) (d : Status) (r k ax dx : Nat) (z : Bool)
    (good : st i &&& 0x1e = 0) (quiet : st i &&& 1 = 0) :
    run st d 6 (polling x r i k ax dx z) =
      some ⟨⟨0x11e234,0x11b018,Hello.sampled ax (st i),k,0x3fd,0x11b408+r,true,i+1,Hello.bytes⟩,x,r⟩ := by
  have h := sample t st d r i k ax dx z
  rw [good, show ((0 : UInt8) == 0) = true by rfl] at h
  refine join (k := 2) h ?_
  refine fire (at_11e230 t) rfl (by decide) rfl ?_
  refine fire (at_11e232 t) rfl (by decide) rfl ?_
  simp only [run, act, sensed, Hello.low, quiet]
  rfl

theorem miss {k : Nat} (t : Text x.m.mem) (d : Status) (r ax dx : Nat) (z : Bool)
    (le : 1 < k ∧ k ≤ 1000000) (good : st i &&& 0x1e = 0) (quiet : st i &&& 1 = 0) :
    run st d 8 (polling x r i k ax dx z) =
      some (polling x r (i+1) (k-1) (Hello.sampled ax (st i)) 0x3fd false) := by
  refine join (k := 2) (before_dec t d r k ax dx z good quiet) ?_
  refine fire (at_11e234 t) rfl (by decide) rfl ?_
  refine fire (at_11e237 t) rfl (by decide) rfl ?_
  have dec : (k+2^32-1) % 2^32 = k-1 := by omega
  have nz : k-1 ≠ 0 := by omega
  simp only [run, act, dec, beq_eq_false_iff_ne.mpr nz]
  rfl

theorem exhaust (t : Text x.m.mem) (d : Status) (r ax dx : Nat) (z : Bool)
    (good : st i &&& 0x1e = 0) (quiet : st i &&& 1 = 0) :
    run st d 10 (polling x r i 1 ax dx z) = some (failed x r (i+1) 0) := by
  refine join (k := 4) (before_dec t d r 1 ax dx z good quiet) ?_
  refine fire (at_11e234 t) rfl (by decide) rfl ?_
  refine fire (at_11e237 t) rfl (by decide) rfl ?_
  simp only [act, show (1+2^32-1) % 2^32 = (0 : Nat) by decide]
  exact fail_ret t st d r (i+1) 0 (Hello.sampled ax (st i)) true

#print axioms hit
#print axioms error_ret
#print axioms miss
#print axioms exhaust
end FormLang.Architecture.ServiceResidentWitnessElf.Nonce
