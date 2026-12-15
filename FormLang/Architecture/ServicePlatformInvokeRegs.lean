import FormLang.Architecture.ServicePlatformShimRet

namespace FormLang.Architecture.ServicePlatformInvokeRegs
open Backend.X64 Sys Sys.KBootPages

theorem sources_at {x y : XSt} {n} (t : Tenant) (p : ServicePlatformShimReturn.Published x y n t)
    (wr : Guest.Exit.Writable t x.m) (ptr : x.r 12 = Placement.dataVA t) :
    Guest.Exit.Writable t (exec1 .ret y).m ∧ (exec1 .ret y).r 12 = Placement.dataVA t ∧
    (exec1 .ret y).r 0 = 1 ∧ (exec1 .ret y).r 2 = ServicePlatformShimReturn.answer t := by
  have s := p.post.stable
  have w : Guest.Exit.Writable t y.m := by
    simpa only [Guest.Exit.Writable, X86.pcid, X86.allowed, s.tlb, s.cr3, s.cpl, s.smap,
      s.ac, s.pkru] using wr
  have base : (exec1 .ret y).r 12 = Placement.dataVA t :=
    (p.post.restored 12 (by decide)).trans ptr
  obtain ⟨ok, val, _⟩ := Guest.Exit.output (x := exec1 .ret y) w base
  exact ⟨w, base, ok.symm.trans p.ok, val.symm.trans p.value⟩

theorem sources {x y : XSt} {n} (p : ServicePlatformShimReturn.Published x y n)
    (wr : Guest.Exit.Writable .a x.m) (ptr : x.r 12 = Placement.dataVA .a) :
    Guest.Exit.Writable .a (exec1 .ret y).m ∧ (exec1 .ret y).r 12 = Placement.dataVA .a ∧
    (exec1 .ret y).r 0 = 1 ∧ (exec1 .ret y).r 2 = 42 :=
  sources_at .a p wr ptr

theorem control (x : XSt) (src d : Nat) :
    (Guest.Exit.store x src d).m.cr3 = x.m.cr3 ∧ (Guest.Exit.store x src d).m.cpl = x.m.cpl ∧
    (Guest.Exit.store x src d).m.pkru = x.m.pkru ∧ ∀ r, (Guest.Exit.store x src d).r r = x.r r := by
  simp only [Guest.Exit.store, exec1, x86, X86.step]
  split <;> exact ⟨rfl, rfl, rfl, fun _ => rfl⟩

#print axioms sources_at
#print axioms sources
#print axioms control
end FormLang.Architecture.ServicePlatformInvokeRegs
