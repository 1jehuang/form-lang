import FormLang.Architecture.ServicePilotProbePoint
import FormLang.Architecture.ServicePilotProbeVector

/-! Project the live UD2 through the installed hardware gate and the linked
zero-error stub. UD2 saves its own PC, not the next PC. As for BootGate,
the selector and stack are installed, delivery does not fault, and the
page-table updates used by the supervisor are projected. The stub is
checked in the linked image, not fetched through an evolving kernel TLB. -/
namespace FormLang.Architecture.ServicePilotProbeTrap
open Backend.X64
open Sys.X86Trap (St deliver)
open BootGate (project prior push)
open ServicePilotWitnessElf (pilot)
open ServicePilotPrefixTimer (view supervisor)
open ServicePilotLoadedRun (load)
open ServicePilotProbePoint (Point pc)
open ServicePilotProbeVector (decode selected stub)

def trap (v : St) (gf : Nat → Nat) : BootInterrupt.Trap :=
  ⟨6,0,v.rip,v.rflags,8*v.rsp,v.ss,v.gpr,decide (gf v.rflags / 1024 % 2 = 1)⟩

def fault (gatePC : Option Nat) (lookup : Nat → Option (Nat × Nat)) (s : XSt) (v : St) (gf : Nat → Nat) : Option XSt := do
  let gate ← gatePC
  let hw := deliver gate gf (prior s false v)
  let (vector, next) ← lookup hw.rip
  guard (next == 0x100239)
  return project s {push vector (push 0 hw) with rip := next}

theorem normalize {gatePC : Option Nat} {lookup : Nat → Option (Nat × Nat)}
    (gate : gatePC = some 0x10017a) (site : lookup 0x10017a = some (6,0x100239)) {v : St} (cs : v.cs = 0x23) (top : 8*v.rsp0 = 0x10d000)
    (s : XSt) (gf : Nat → Nat) :
    fault gatePC lookup s v gf = some (BootInterrupt.install s false (trap v gf)) := by
  have rip : (deliver 0x10017a gf (prior s false v)).rip = 0x10017a := rfl
  subst gatePC
  unfold fault
  simp only [Option.bind_eq_bind, Option.bind, rip, site]
  exact congrArg some (BootGate.normalized_no_error (i := false) cs top s 0x10017a 6 gf)

def ud (y : XSt) (v : St) (gf : Nat → Nat) : Option XSt :=
  if ServicePilotProbeBytes.window y v.rip 2 = [some 0x0f, some 0x0b] then
    fault (ServicePilotIDT.target pilot 6 false) (decode pilot) (supervisor y) v gf else none

private theorem hit {y : XSt} {v : St} (gf : Nat → Nat)
    (bytes : ServicePilotProbeBytes.window y v.rip 2 = [some 0x0f, some 0x0b])
    (cs : v.cs = 0x23) (top : 8*v.rsp0 = 0x10d000) :
    ud y v gf = some (BootInterrupt.install (supervisor y) false (trap v gf)) :=
  (ite_eq_left bytes).trans (normalize (lookup := decode pilot) selected stub cs top (supervisor y) gf)

theorem delivered {ram x u y} (p : Point ram x 6 3 u y) (gf : Nat → Nat) :
    let v := view (load pilot ram) u y (pc 6)
    ud y v gf = some (BootInterrupt.install (supervisor y) false (trap v gf)) ∧
    (trap v gf).ip = 0x200017 := by
  let v := view (load pilot ram) u y (pc 6)
  have bytes : ServicePilotProbeBytes.window y v.rip 2 = [some 0x0f, some 0x0b] := p.terminal
  exact ⟨hit (y := y) (v := v) gf bytes p.irq.cs p.irq.top, rfl⟩

#print axioms normalize
#print axioms delivered
end FormLang.Architecture.ServicePilotProbeTrap
