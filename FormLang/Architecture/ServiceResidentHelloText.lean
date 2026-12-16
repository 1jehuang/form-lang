import FormLang.Architecture.ServiceResidentPrime
import FormLang.Architecture.ServiceResidentHelloStep

namespace FormLang.Architecture.ServiceResidentWitnessElf.Hello

theorem attached {x u} (p : Prime.Setup x u) :
    Text u.mem ∧ start u = beginAt [] 0 u.ax u.cx u.dx u.zf := by
  obtain ⟨v,c⟩ := p.cuts 1419 (Nat.le_refl _)
  have eq := Option.some.inj (c.taken.symm.trans p.actual)
  subst v
  obtain ⟨pc,sp,di,slot⟩ := p.boundary
  refine ⟨⟨c.loop,c.data,slot⟩,?_⟩
  unfold start
  rw [pc,sp,di]
  rfl

theorem ready_at {m : Prime.Mem} {a : List UInt8} {i k : Nat} {b : UInt8}
    (last : bytes = a ++ [b]) (t : Text m) :
    (sentByte a b i k true).pc = 0x11e21d ∧ (sentByte a b i k true).di = 0x1007c7 ∧
    (sentByte a b i k true).ax = 10 ∧ (sentByte a b i k true).sent = bytes := by
  have newline : bytes.getLast? = some 10 := by decide +kernel
  rw [last,List.getLast?_concat] at newline
  refine ⟨rfl,?_,congrArg UInt8.toNat (Option.some.inj newline),last.symm⟩
  change 0x1007c0 + (a ++ [b]).length = 0x1007c7
  rw [← last,← t.data,ServiceLoader.block,List.length_ofFn]

#print axioms attached
#print axioms ready_at
end FormLang.Architecture.ServiceResidentWitnessElf.Hello
