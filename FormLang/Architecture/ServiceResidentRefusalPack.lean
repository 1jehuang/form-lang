import FormLang.Architecture.ServiceResidentMaskReturn
import FormLang.Architecture.ServiceResidentPacketDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Refusal
open Backend.X64
open ServicePilotLiveDecode (bytes)
open ServicePilotWirePoll (Status)
open ServiceResidentWipe
open Sys.KResident (Entry)
open Packet (Code)

/-- Snapshot the fixed resident projection at the refusal epilogue. -/
def entry (x : XSt) (i r : Nat) (out : List UInt8) : Enroll.S :=
  { base := x, pc := 0x11e450, reads := i, rx := r, sent := out
    ax := x.r 0, cx := x.r 1, dx := x.r 2, bx := x.r 3
    sp := x.r 4, bp := x.r 5, si := x.r 6, di := x.r 7
    r8 := x.r 8, r9 := x.r 9, r10 := x.r 10, r11 := x.r 11
    r12 := x.r 12, r15 := x.r 15, zf := x.zf, cf := x.cf }

theorem entry_cpu (x : XSt) (i r : Nat) (out : List UInt8) :
    Enroll.machine (entry x i r out) = x := by
  have hr : (Enroll.machine (entry x i r out)).m.reg = x.m.reg := by
    funext q
    dsimp only [Enroll.machine]
    split <;> rfl
  dsimp only [Enroll.machine] at hr ⊢
  rw [hr]
  rfl

#print axioms entry_cpu

end FormLang.Architecture.ServiceResidentWitnessElf.Refusal
