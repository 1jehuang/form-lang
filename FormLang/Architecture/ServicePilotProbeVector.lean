import FormLang.Architecture.ServicePilotRetirement

/-! Pilot #UD entry under the installation and stable-IDT assumptions of
`BootIDT`. Decode the linked bytes, not a live instruction fetch. -/
namespace FormLang.Architecture.ServicePilotProbeVector
open BootIDT
open ServicePilotWitnessElf (pilot pilotView)
open Sys.KBootPages (le)
set_option maxRecDepth 4096

/-- The exception loop writes the low half only. Later gates miss slot six. -/
private theorem slot (b : ByteArray) :
    built b ServicePilotIDT.setup 0x102060 =
      ⟨le b 0x1758 4 % 65536, 8, 0x8e00, le b 0x1758 4 / 65536 % 65536,
        le (b.extract 0x3068 0x3070) 0 8⟩ := by
  rfl

theorem descriptor : built pilot ServicePilotIDT.setup 0x102060 =
    ⟨0x17a, 8, 0x8e00, 16, 0⟩ := by
  rw [slot, pilotView.le, pilotView.extract]
  decide +kernel

private theorem choice {b : ByteArray} (ok : ServicePilotIDT.check b)
    (desc : built b ServicePilotIDT.setup 0x102060 = ⟨0x17a, 8, 0x8e00, 16, 0⟩)
    (sw : Bool) : ServicePilotIDT.target b 6 sw =
    if sw then none else some 0x10017a := by
  unfold ServicePilotIDT.target
  rw [ok]
  simp only [ServicePilotIDT.check, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨s,_⟩,idtr⟩,_⟩,_⟩,_⟩,_⟩ := ok
  rw [s,idtr]
  unfold select
  rw [show le PairedImage.idtr 2 8 + 16*6 = 0x102060 by decide +kernel, desc]
  cases sw <;> decide +kernel

theorem selected : ServicePilotIDT.target pilot 6 false = some 0x10017a :=
  choice ServicePilotRetirement.pilot_checks.idt descriptor false

theorem denied : ServicePilotIDT.target pilot 6 true = none :=
  choice ServicePilotRetirement.pilot_checks.idt descriptor true

/-- PUSH 0, PUSH vector, JMP rel32. Only nonnegative sign-extended
operands are supported. The linked kernel starts at file offset 0x1000. -/
def decode (b : ByteArray) (pc : Nat) : Option (Nat × Nat) := do
  guard (0x100000 ≤ pc)
  let off := pc - 0x100000 + 0x1000
  let w := b.extract off (off + 9)
  guard (w.size == 9)
  guard (le w 0 1 == 0x6a && le w 1 1 == 0 && le w 2 1 == 0x6a && le w 4 1 == 0xe9)
  let vec := le w 3 1
  let disp := le w 5 4
  guard (vec < 128 ∧ disp < 0x80000000)
  return (vec, pc + 9 + disp)

theorem window : pilot.extract 0x117a 0x1183 =
    ⟨#[0x6a, 0, 0x6a, 6, 0xe9, 0xb6, 0, 0, 0]⟩ := by
  rw [pilotView.extract]
  decide +kernel

theorem stub : decode pilot 0x10017a = some (6, 0x100239) := by
  unfold decode
  simp only [show 0x10017a - 0x100000 + 0x1000 = 0x117a by decide,
    show 0x117a + 9 = 0x1183 by decide, window]
  decide +kernel

end FormLang.Architecture.ServicePilotProbeVector
