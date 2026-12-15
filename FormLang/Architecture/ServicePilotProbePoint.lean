import FormLang.Architecture.ServicePilotProbeBytes
import FormLang.Architecture.ServicePilotTickSwitch

/-! Live probe boundaries. The stack and the data marker are in the same
machine that supplies the instruction bytes and the IRQ snapshot. As in
PrefixTimer, reading those bytes is a query, not an extra retired step. -/
namespace FormLang.Architecture.ServicePilotProbePoint
open Backend.X64
open BootByteWalk (Bytes)
open Sys.X86Trap (St)
open ServicePilotWitnessElf (pilot)
open ServicePilotLoadedRun (load)
open ServicePilotPrefixTimer (IRQReady supervisor)
open ServicePilotOneLoad (Fetch)
open ServicePilotProbeBytes (window stopBytes)
open ServicePilotCallerFrame (before)

def pc (v : Nat) := if v = 6 then 0x200017 else 0x200027

structure Point (ram : Bytes) (x : XSt) (v credit : Nat) (u : St) (y : XSt) : Prop where
  irq : IRQReady (load pilot ram) u y (pc v) credit
  idle : y.m.mem 0x113000 = 0
  vector : y.m.mem 0x117000 = v
  data : y.m.mem 0x107000 = 1
  stack : y.m.mem 0x108ff8 = 1
  inactive : ∀ tag : Nat, tag ≠ 0 → (supervisor y).m.tlb tag = fun _ => none
  key : y.m.pkru = 0
  controller : ∀ a, 0x117000 ≤ a → y.m.mem a = (before x).m.mem a
  text : ServicePilotLiveDecode.Text (load pilot ram) y
  fetch : Fetch (load pilot ram) y
  terminal : window y (pc v) 2 = (stopBytes v).map some

theorem refetch {ram x v credit u y z} (p : Point ram x v credit u y)
    (f : Fetch (load pilot ram) z) : window z (pc v) 2 = (stopBytes v).map some := by
  rw [← p.terminal]
  apply List.map_congr_left
  intro i hi
  have bound := List.mem_range.mp hi
  have lo : 0x200000 ≤ pc v + i := by unfold pc; split <;> omega
  have top : pc v + i < 0x2001a2 := by unfold pc; split <;> omega
  exact (f _ lo top).2.2.1.trans (p.fetch _ lo top).2.2.1.symm

#print axioms refetch
end FormLang.Architecture.ServicePilotProbePoint
