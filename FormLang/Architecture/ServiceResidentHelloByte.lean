import FormLang.Architecture.ServiceResidentHelloDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Hello

theorem length : bytes.length = 7 := by decide +kernel

private theorem splitLength (a : List UInt8) (b : UInt8) (c : List UInt8)
    (eq : bytes = a ++ b :: c) : a.length + (c.length + 1) = 7 := by
  simpa only [eq, List.length_append, List.length_cons] using length

theorem byte {m : Prime.Mem} (t : Text m) (a : List UInt8) (b : UInt8) (c : List UInt8)
    (eq : bytes = a ++ b :: c) : Prime.image m (0x1007c0 + a.length) = b := by
  have h := splitLength a b c eq
  have lt : a.length < 7 := by omega
  have read := congrArg (fun xs => xs[a.length]?) (t.data.trans eq)
  unfold ServiceLoader.block at read
  rw [List.getElem?_ofFn, List.getElem?_append_right (Nat.le_refl _)] at read
  simpa [lt] using read

theorem next (a : List UInt8) (b : UInt8) (c : List UInt8) (eq : bytes = a ++ b :: c) :
    (0x1007c0 + a.length + 1) % 2^64 = 0x1007c0 + (a ++ [b]).length ∧
    (0x1007c0 + a.length + 1 = 0x1007c7 ↔ c = []) ∧
    (0x1007c0 + a.length + 1 + 2^64 - 1) % 2^64 = 0x1007c0 + a.length := by
  have h := splitLength a b c eq
  rw [List.length_append, List.length_singleton, ← List.length_eq_zero_iff]
  omega

end FormLang.Architecture.ServiceResidentWitnessElf.Hello
