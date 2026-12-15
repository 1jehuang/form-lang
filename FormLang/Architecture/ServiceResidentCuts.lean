import FormLang.Architecture.ServicePilotTickRound
import FormLang.Architecture.ServiceResidentSame
import FormLang.Architecture.ServiceResidentCalls

namespace FormLang.Architecture.ServiceResidentWitnessElf.Preemption
open Backend.X64 Sys.KService
open Sys.X86Trap (St)
open ServicePilotInvokeSafety (SafeCall entryState)
open ServicePilotTickRound (Pattern)
open ServicePilotTickPrefix (One Two one)
open ServicePilotTickSync (Sync)
open ServicePilotLiveDecode renaming Trace → Live
open ServicePilotRetirement (Endpoint)

/-- Stop before RET. The last switch supplies the restore state and the
start of the suffix, even when that suffix has length zero. -/
def Path {ram s c q next b u z o m} (cl : SafeCall ram s c q next b u z o m)
    (r : Pattern m) (v : St) (w : XSt) : Prop :=
  match r with
  | .quiet => v = u ∧ w = z
  | .once a i _ => ∃ pc y x, One cl a i pc y x v ∧
      Live pc x 0x2001a1 w (m-i) ∧ Sync 2 z w
  | .twice a d i j _ => ∃ pc y x v₁, ∃ first : One cl a i pc y x v₁,
      ∃ p t h x', Two first d j p t h x' v ∧
        Live p x' 0x2001a1 w (m-(i+j)) ∧ Sync 1 z w

theorem cut {ram s c q next b u z o m} (cl : SafeCall ram s c q next b u z o m)
    (idle : c.m.mem 0x113000 = 0) (r : Pattern m) :
    ∃ v w, Path cl r v w ∧ v.cs = 0x23 ∧ w.m.mem 0x113000 = 0 ∧
      Endpoint resident q (entryState s c q u) w := by
  cases r with
  | quiet =>
    exact ⟨u, z, ⟨rfl, rfl⟩, cl.execution.start.initial.cs,
      (ServicePilotTickOperand.peer cl cl.decoded.run.invoke).trans idle,
      Same.endpoint (ServiceResidentCalls.endpoint cl.execution.run)⟩
  | once a i fit =>
    obtain ⟨pc, y, x, v, f⟩ := one cl idle a i fit
    obtain ⟨w, _, h⟩ := ServicePilotTickComplete.finish f.point
    exact ⟨v, w, ⟨pc, y, x, f, h.path, h.sync⟩, f.point.cs, h.sync.idle,
      Same.endpoint h.done.endpoint⟩
  | twice a d i j fit =>
    obtain ⟨pc, y, x, v₁, f⟩ := one cl idle a i (by omega)
    obtain ⟨p, t, h, x', v, g⟩ := f.two d j fit
    obtain ⟨w, _, e⟩ := ServicePilotTickComplete.finish g.point
    exact ⟨v, w, ⟨pc, y, x, v₁, f, p, t, h, x', g, e.path, e.sync⟩,
      g.point.cs, e.sync.idle, Same.endpoint e.done.endpoint⟩

#print axioms cut
end FormLang.Architecture.ServiceResidentWitnessElf.Preemption
