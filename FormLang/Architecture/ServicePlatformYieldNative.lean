import FormLang.Architecture.ServicePlatformInt

namespace FormLang.Architecture.ServicePlatformYieldNative
open Backend.X64 BootCallSite BootPair

/-- A live peer selects the 22-step path and the nonzero reload branch. -/
theorem execute_at (i : Bool) {code : ByteArray} {y : XSt} (cert : PairedImage.accept code = true)
    (r : BootCallSite.Ready y i true) (peer : y.m.mem (BootPair.token (!i)) = BootPair.token (!i)) :
    ∃ z, XSteps Backend.X64.Dispatch.program 0 (issue service y) 24 z 22 ∧
      z.m.mem (z.r RSP) = 0x100326 ∧ (reload service z).r 0 = BootPair.token (!i) ∧
      nextPC service z = 0x100337 ∧ (reload service z).m.mem (BootPair.token i) = BootPair.token i ∧
      ∀ a, (a < BootWrapped.stack i - 48 ∨ BootInterrupt.frame i ≤ a) → a ≠ BootPair.token i → a ≠ 0x101130 →
        (reload service z).m.mem a = y.m.mem a := by
  obtain ⟨c,site,_,args,z,run,_,ra,_,read,pc,res⟩ := BootCallSite.execute cert r
  have eq := Option.some.inj (site.symm.trans (linked cert).1)
  subst c
  have ptr : (issue service y).r 6 = slot (!i) := args.2.1
  have mem := (issued r).2.2.2.1
  have ne : 8*slot (!i) ≠ BootWrapped.stack i := by cases i <;> decide
  have addr : 8*slot (!i) = token (!i) := by cases i <;> decide
  rw [ptr,mem,X86.upd,ite_eq_right ne,addr,peer] at run
  rw [addr,peer] at res
  rw [res] at pc
  cases i <;> exact ⟨z,run,ra,read.trans res,pc,ServiceResume.published r run⟩

theorem execute {code : ByteArray} {y : XSt} (cert : PairedImage.accept code = true)
    (r : BootCallSite.Ready y false true) (peer : y.m.mem 0x113000 = 0x113000) :
    ∃ z, XSteps Backend.X64.Dispatch.program 0 (issue service y) 24 z 22 ∧
      z.m.mem (z.r RSP) = 0x100326 ∧ (reload service z).r 0 = 0x113000 ∧
      nextPC service z = 0x100337 ∧ (reload service z).m.mem 0x109000 = 0x109000 ∧
      ∀ a, (a < 0x10cf18 ∨ 0x10cf50 ≤ a) → a ≠ 0x109000 → a ≠ 0x101130 →
        (reload service z).m.mem a = y.m.mem a := by
  exact execute_at false cert r peer

end FormLang.Architecture.ServicePlatformYieldNative
