import FormLang.Architecture.ServiceResidentHelloRun
import FormLang.Architecture.ServiceResidentHelloByte

namespace FormLang.Architecture.ServiceResidentWitnessElf.Hello

theorem write_byte {m} (t : Text m) (st : ServicePilotWirePoll.Status)
    (a : List UInt8) (b : UInt8) (c : List UInt8) (eq : bytes = a ++ b :: c) (i k ax : Nat) :
    run m st 6 (writable a i k ax) = some (sentByte a b i k c.isEmpty) := by
  obtain ⟨inc, last, back⟩ := next a b c eq
  have raw : 0x1007c0 + a.length + 1 = 0x1007c0 + (a ++ [b]).length := by
    rw [List.length_append, List.length_singleton, Nat.add_assoc]
  have flag : ((0x1007c0 + a.length + 1) % 2^64 == 0x1007c7) = c.isEmpty := by
    rw [inc, ← raw, Bool.eq_iff_iff, beq_iff_eq, last, List.isEmpty_iff]
  refine fire (at_11e206 t) rfl (by decide) rfl ?_
  refine fire (at_11e20a t) rfl (by decide) rfl ?_
  refine fire (at_11e20f t) rfl (by decide) rfl ?_
  refine fire (at_11e213 t) rfl (by decide) rfl ?_
  refine fire (at_11e214 t) rfl (by decide) rfl ?_
  refine fire (at_11e21b t) rfl (by decide) rfl ?_
  simp only [run, act, writable, sentByte, beginAt, flag]
  rw [inc, ← raw, back, byte t a b c eq, show b.toNat.toUInt8 = b by simp]

#print axioms write_byte
end FormLang.Architecture.ServiceResidentWitnessElf.Hello
