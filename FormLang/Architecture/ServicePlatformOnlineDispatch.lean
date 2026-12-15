import FormLang.Architecture.ServicePlatformOnlineStop
import FormLang.Architecture.ServicePlatformPaidRun

/-! Stop on the selected dispatcher PC and return the unspent handler budget. -/
namespace FormLang.Architecture.ServicePlatformOnlineDispatch
open BootSerialReturn (S)
open ServicePlatformSettleDispatchRun (step run)
open ServicePlatformSettleDispatch (dest)
open ServicePlatformFrontStep (start)

def accept (lsr : Nat → Nat) (i : Bool) (m : BootByteWalk.Bytes) (x : Backend.X64.XSt)
    (fuel : Nat) : Option (S × Nat) :=
  ServicePlatformOnlineStop.seek (step lsr m) (fun u => u.pc == dest i) fuel (start x)

theorem exact {lsr i m x fuel u left} :
    accept lsr i m x fuel = some (u,left) ↔
      ∃ n, fuel = n + left ∧ ServicePlatformPaidRun.accept lsr i m x n = some u := by
  constructor
  · intro ok
    obtain ⟨n,eq,path,last⟩ := ServicePlatformOnlineStop.sound ok
    refine ⟨n,eq,?_⟩
    simp [ServicePlatformPaidRun.accept,run,path,guard,eq_of_beq last]
  · rintro ⟨n,rfl,ok⟩
    unfold ServicePlatformPaidRun.accept at ok
    obtain ⟨v,path,h⟩ := Option.bind_eq_some_iff.mp ok
    by_cases last : v.pc = dest i
    · simp [guard,last] at h
      subst v
      unfold accept
      refine ServicePlatformOnlineStop.hit path (by simp [last]) ?_ left
      intro j lt w prePath hit
      apply Nat.ne_of_lt lt
      refine (ServicePlatformHandlerStop.exactAt (step lsr m) (dest i) ?_ path last j).mp
        ⟨w,prePath,eq_of_beq hit⟩
      intro a pc
      exact ServicePlatformSettleDispatchRun.stop lsr m a (by rw [pc]; cases i <;> decide)
    · simp [guard,last] at h
      contradiction

#print axioms exact
end FormLang.Architecture.ServicePlatformOnlineDispatch
