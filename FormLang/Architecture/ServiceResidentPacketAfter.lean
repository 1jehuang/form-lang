import FormLang.Architecture.ServiceResidentPacketResult
import FormLang.Architecture.ServiceResidentPacketOrigin

namespace FormLang.Architecture.ServiceResidentWitnessElf.Packet
open Backend.X64
open Dispatch.Low (touch)
open Scrub.Low (byte)
open Admission (slotLayout outer inner start octet)
open Gate (S)

theorem Frame.live {x y} (p : Frame x y) {ram nonce n s fs}
    (a : Controller.Live ram nonce n s fs x) : Controller.Live ram nonce n s fs y := by
  apply a.transport
  exact ⟨p.regs RSP (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide), fun b _ _ => congrFun p.mem b⟩

theorem Frame.choose {x y} (p : Frame x y) (i : Nat) :
    Admission.choose y i = Admission.choose x i := by
  have bytes (b n : Nat) : Admission.read y b n = Admission.read x b n := by
    induction n generalizing b with
    | zero => rfl
    | succ n ih => simp only [Admission.read, octet, byte_eq p.mem, ih]
  have epoch (k b n : Nat) : Admission.little k y b n = Admission.little k x b n := by
    induction n generalizing b with
    | zero => rfl
    | succ n ih => simp only [Admission.little, byte_eq p.mem, ih]
  simp only [Admission.choose, Admission.account, Admission.parse, outer, inner, octet,
    p.mem, byte_eq p.mem, bytes, epoch]
  rfl

#print axioms Frame.live
#print axioms Frame.choose

end FormLang.Architecture.ServiceResidentWitnessElf.Packet
