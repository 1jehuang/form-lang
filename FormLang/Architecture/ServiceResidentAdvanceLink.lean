import FormLang.Architecture.ServiceResidentAdvanceRegion

namespace FormLang.Architecture.ServiceResidentWitnessElf.Advance
open Backend.X64
open ServicePilotLiveDecode (bytes)
open ServicePilotWirePoll (Status)
open ServiceResidentWipe
open Sys.KResident (Entry)
open Packet (Code)
open Sys.KReady.Progress (Call Invocation maskFlag Fragment Round)
open Sys.Kernel (CUR)
open Sys.KReady.X64 (addr)

theorem follow : Block 14 [.test 12, .jz 20, .lea 2 10 11, .leaS 14 15 2, .ld 10 14] := by
  refine .cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ .nil))))
  · refine plain (i := .test 12) (fun _ => trivial) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩) (fun _ => rfl) ?_
    intro x m q h
    cases h
    change scanning x at m
    exact m
  · refine plain (i := .jz 20) (fun _ => trivial) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩) (fun _ => rfl) ?_
    intro x m q h
    cases h
    change scanning x at m
    cases x.zf <;> first | exact m | exact m.1.1.1
  · refine plain (i := .lea 2 10 11) (fun _ => trivial) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩) (fun _ => rfl) ?_
    intro x m q h
    cases h
    change scanning x at m
    refine ⟨m, ?_⟩
    change x.r 10 + x.r 11 = x.r 10 + 3
    rw [m.2.2]
  · refine plain (i := .leaS 14 15 2) (fun _ => trivial) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩) (fun _ => rfl) ?_
    intro x m q h
    cases h
    change scanning x ∧ x.r 2 = x.r 10 + 3 at m
    refine ⟨m.1, ?_⟩
    change x.r 15 + 8 * x.r 2 = addr (x.r 10 + 3)
    rw [m.2, m.1.1.1.2.2]; rfl
  · intro x r m
    change scanning x ∧ x.r 14 = addr (x.r 10 + 3) at m
    have gp : Scheduler.GP (x.r 14) := by
      have := m.1.2.1.range
      rw [m.2]; unfold Scheduler.GP addr Sys.KReady.X64.base; omega
    have hit := r.ring _ gp false
    have tr := Dispatch.Low.translate (a := x.m.reg 14) hit
    have row : Row (x.m.mem (x.r 14)) := by rw [m.2]; exact r.link _ m.1.2.1
    refine ⟨⟨gp,hit⟩, ?_⟩
    simp only [exec1, x86, X86.step, tr]
    refine ⟨r.same ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl, fun _ _ _ => rfl, ?_⟩
    intro q h
    cases h
    exact ⟨m.1.1, row, m.1.2.2⟩

#print axioms follow
end FormLang.Architecture.ServiceResidentWitnessElf.Advance
