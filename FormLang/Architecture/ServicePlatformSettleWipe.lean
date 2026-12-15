import FormLang.Architecture.ServicePlatformSettleDispatch

namespace FormLang.Architecture.ServicePlatformSettleWipe
open Sys.KBootPages
open Sys.KBootQuota (job data)
open ServicePlatformInitBytes (byte readback)
open ServicePlatformExitReset (output)
open ServicePlatformSettleDispatch (Sent)
open Backend.X64.Scrub.Low (first outside stack)

private theorem aligned {i : Bool} {a : Nat} (ha : privateByte (job i) a) :
    ∃ k, k < 1024 ∧ 8 * data i + 8*k = a - a%8 := by
  refine ⟨(a - 8 * data i)/8, ?_⟩
  cases i <;> simp [privateByte, job, root, data] at ha ⊢ <;> omega

variable {lsr m x t j i y v z r f g} (s : Sent lsr m x t j i y v z r f g)
include s

theorem clean (a : Nat) (ha : privateByte (job i) a) : byte (output z) a = 0 := by
  obtain ⟨k,lt,eq⟩ := aligned ha
  unfold byte
  rw [← eq, s.clear k lt, Nat.zero_div, Nat.zero_mod]
  rfl

theorem table (a : Nat) (ha : privateByte (job (!i)) a) : byte (output z) a = m a := by
  apply readback
  obtain ⟨k,lt,eq⟩ := aligned ha
  have h : privateByte (job (!i)) (a - a%8) := by
    unfold privateByte at ha ⊢
    omega
  obtain ⟨_,_,_,p,_⟩ := s.settled.calls
  have tr := s.settled.trace
  have fr := ServicePlatformSettleDispatchLedger.data s.frame (!i) k lt
  rw [eq] at fr
  refine fr.trans ((ServicePlatformSettleFrame.kept tr p _ ?_ ?_).trans
    ((tr.reset.effect.frame _ ?_ ?_).trans
      ((tr.reset.ready.payload _ _ h).1.trans (congrFun tr.reset.mem _))))
  · cases i <;> simp [job, privateByte, root] at h <;> omega
  · cases i <;> simp [job, privateByte, root, ServicePlatformSettleABI.slot,
      ServiceHandoff.jobId, stack] at h ⊢ <;> omega
  · cases i <;> simp [job, privateByte, root, outside, ServiceHandoff.jobId, stack] at h ⊢ <;> omega
  · intro n hn
    cases i <;> simp [job, privateByte, root, ServiceHandoff.jobId, first] at h ⊢ <;> omega

#print axioms clean
#print axioms table
end FormLang.Architecture.ServicePlatformSettleWipe
