import FormLang.Architecture.ServicePlatformInt

namespace FormLang.Architecture.ServicePlatformYieldNative
open Backend.X64 BootCallSite BootPair

/-- A live peer selects the 22-step path and the nonzero reload branch. -/
theorem execute {code : ByteArray} {y : XSt} (cert : PairedImage.accept code = true)
    (r : BootCallSite.Ready y false true) (peer : y.m.mem 0x113000 = 0x113000) :
    ∃ z, XSteps Backend.X64.Dispatch.program 0 (issue service y) 24 z 22 ∧
      z.m.mem (z.r RSP) = 0x100326 ∧ (reload service z).r 0 = 0x113000 ∧
      nextPC service z = 0x100337 ∧ (reload service z).m.mem 0x109000 = 0x109000 ∧
      ∀ a, (a < 0x10cf18 ∨ 0x10cf50 ≤ a) → a ≠ 0x109000 → a ≠ 0x101130 →
        (reload service z).m.mem a = y.m.mem a := by
  obtain ⟨c,site,_,args,z,run,_,ra,_,read,pc,res⟩ := BootCallSite.execute cert r
  have eq := Option.some.inj (site.symm.trans (linked cert).1)
  subst c
  have ptr : (issue service y).r 6 = slot (!false) := args.2.1
  have mem := (issued r).2.2.2.1
  have ne : 8*slot (!false) ≠ BootWrapped.stack false := by decide
  change y.m.mem (8*slot (!false)) = 0x113000 at peer
  rw [ptr,mem,X86.upd,ite_eq_right ne,peer] at run
  rw [peer] at res
  rw [res] at pc
  exact ⟨z,run,ra,read.trans res,pc,ServiceResume.published r run⟩

end FormLang.Architecture.ServicePlatformYieldNative
