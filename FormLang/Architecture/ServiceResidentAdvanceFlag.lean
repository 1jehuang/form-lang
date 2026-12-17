import FormLang.Architecture.ServiceResidentAdvanceRegion

namespace FormLang.Architecture.ServiceResidentWitnessElf.Advance
open Backend.X64
open ServicePilotLiveDecode (bytes)
open ServicePilotWirePoll (Status)
open ServiceResidentWipe
open Sys.KResident (Entry)
open Packet (Code)
open Sys.KReady.Progress (Call Invocation maskFlag Fragment Round)
open Sys.KReady.X64 (addr)

theorem flag : Block 19 [.lea 1 10 6, .leaS 14 15 1, .ld 8 14, .test 8, .jz 6] := by
  refine .cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ .nil))))
  · refine plain (i := .lea 1 10 6) (fun _ => trivial) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩) (fun _ => rfl) ?_
    intro x m q h
    cases h
    change scanning x at m
    exact ⟨m, congrArg (x.r 10 + ·) m.1.1.2.1⟩
  · refine plain (i := .leaS 14 15 1) (fun _ => trivial) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩) (fun _ => rfl) ?_
    intro x m q h
    cases h
    change scanning x ∧ x.r 1 = x.r 10 + 64 at m
    refine ⟨m.1, ?_⟩
    change x.r 15 + 8 * x.r 1 = addr (x.r 10 + 64)
    rw [m.2, m.1.1.1.2.2]; rfl
  · intro x r m
    change scanning x ∧ x.r 14 = addr (x.r 10 + 64) at m
    have gp : Scheduler.GP (x.r 14) := by
      have := m.1.2.1.range
      rw [m.2]
      unfold Scheduler.GP addr Sys.KReady.X64.base
      omega
    have hit := r.ring _ gp false
    refine ⟨⟨gp, hit⟩, ?_⟩
    have tr := Dispatch.Low.translate hit
    change X86.xlate x.m (x.m.reg 14) false = _ at tr
    simp only [exec1, x86, X86.step, tr]
    refine ⟨r.same ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl, fun _ _ _ => rfl, ?_⟩
    intro q h
    cases h
    exact m.1
  · refine plain (i := .test 8) (fun _ => trivial) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩) (fun _ => rfl) ?_
    intro x m q h
    cases h
    exact m
  · refine plain (i := .jz 6) (fun _ => trivial) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩) (fun _ => rfl) ?_
    intro x m q h
    simp only [Backend.X64.next] at h
    split at h <;> cases h <;> exact m

#print axioms flag
end FormLang.Architecture.ServiceResidentWitnessElf.Advance
