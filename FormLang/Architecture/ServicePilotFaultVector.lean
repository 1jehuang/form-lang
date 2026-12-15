import FormLang.Architecture.ServicePilotRetirement

/-! Pilot #PF entry under the installation and stable-IDT assumptions of
`BootIDT`. Decode the linked bytes, not a live instruction fetch. -/
namespace FormLang.Architecture.ServicePilotFaultVector
open BootIDT
open ServicePilotWitnessElf (pilot pilotView)
open Sys.KBootPages (le)
set_option maxRecDepth 4096

def site : Nat := 0x1001bb

/-- The exception loop writes the low half only. Later gates miss slot fourteen. -/
private theorem slot (b : ByteArray) :
    built b ServicePilotIDT.setup 0x1020e0 =
      ⟨le b 0x1778 4 % 65536, 8, 0x8e00, le b 0x1778 4 / 65536 % 65536,
        le (b.extract 0x30e8 0x30f0) 0 8⟩ := by
  rfl

theorem descriptor : built pilot ServicePilotIDT.setup 0x1020e0 =
    ⟨0x1bb, 8, 0x8e00, 16, 0⟩ := by
  rw [slot, pilotView.le, pilotView.extract]
  decide +kernel

private theorem choice {b : ByteArray} (ok : ServicePilotIDT.check b)
    (desc : built b ServicePilotIDT.setup 0x1020e0 = ⟨0x1bb, 8, 0x8e00, 16, 0⟩)
    (sw : Bool) : ServicePilotIDT.target b 14 sw =
    if sw then none else some site := by
  unfold ServicePilotIDT.target
  rw [ok]
  simp only [ServicePilotIDT.check, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨s,_⟩,idtr⟩,_⟩,_⟩,_⟩,_⟩ := ok
  rw [s,idtr]
  unfold select
  rw [show le PairedImage.idtr 2 8 + 16*14 = 0x1020e0 by decide +kernel, desc]
  cases sw <;> decide +kernel

theorem selected : ServicePilotIDT.target pilot 14 false = some site :=
  choice ServicePilotRetirement.pilot_checks.idt descriptor false

theorem denied : ServicePilotIDT.target pilot 14 true = none :=
  choice ServicePilotRetirement.pilot_checks.idt descriptor true

/-- The CPU supplies the error code. Decode one PUSH imm8 and JMP rel8,
restricting both sign-extended operands to the nonnegative range. -/
def decode (b : ByteArray) (pc : Nat) : Option (Nat × Nat) := do
  guard (0x100000 ≤ pc)
  let off := pc - 0x100000 + 0x1000
  let w := b.extract off (off + 4)
  guard (w.size == 4)
  guard (le w 0 1 == 0x6a && le w 2 1 == 0xeb)
  let vec := le w 1 1
  let disp := le w 3 1
  guard (vec < 128 ∧ disp < 128)
  return (vec, pc + 4 + disp)

theorem window : pilot.extract 0x11bb 0x11bf =
    ⟨#[0x6a, 14, 0xeb, 0x7a]⟩ := by
  rw [pilotView.extract]
  decide +kernel

theorem stub : decode pilot site = some (14, 0x100239) := by
  unfold decode
  simp only [show site - 0x100000 + 0x1000 = 0x11bb by decide,
    show 0x11bb + 4 = 0x11bf by decide, window]
  decide +kernel

end FormLang.Architecture.ServicePilotFaultVector
