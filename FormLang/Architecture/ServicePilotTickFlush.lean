import FormLang.Architecture.ServicePilotTickPath

namespace FormLang.Architecture.ServicePilotTickFlush
open Backend.X64 X86 Sys.KBootPages BootCacheLive
open ServicePilotWitnessElf (pilot)

private theorem entered {b : ByteArray} {post : XSt}
    (cert : accept b = true)
    (tables : Tables b post.m.mem)
    (inactive : ∀ tag : Nat, tag ≠ 0 → post.m.tlb tag = fun _ => none)
    (key : post.m.pkru = 0) :
    let t := ServicePilotReadyDerive.entered (ServicePilotIretLink.loaded b post.m) 1
    BootCacheWalk.Ready b .a t ∧ t.tlb = (fun _ _ => none) ∧ t.pkru = 0 := by
  dsimp only
  let k := ServicePilotIretLink.loaded b post.m
  have selected : k.reg 1 = jobCR3 b .a := rfl
  have globals : BootCache.NoGlobalUser k := by
    intro v e hit
    change post.m.tlb GTAG v = some e at hit
    rw [inactive GTAG (by decide)] at hit
    cases hit
  refine ⟨ServicePilotReadyDerive.entered_ready cert tables globals selected, ?_, key⟩
  simp only [accept, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at cert
  have value : k.reg 1 = Sys.KBootPages.root .a * 4096 :=
    selected.trans (cert.2 .a (by simp))
  change (step (.movCr3 1) k).1.tlb = _
  simp only [step, value]
  change invPcid post.m.tlb 0 = _
  funext tag v
  by_cases h : tag = 0
  · simp only [invPcid, ite_eq_left h]
  · simp only [invPcid, ite_eq_right h, inactive tag h]

theorem flush {y post : XSt} {pc : Nat} {t : MSt}
    (ld : ServicePilotTickPath.Loaded y pc post t) (cert : accept pilot = true)
    (tables : Tables pilot post.m.mem)
    (inactive : ∀ tag : Nat, tag ≠ 0 → post.m.tlb tag = fun _ => none)
    (key : post.m.pkru = 0) :
    BootCacheWalk.Ready pilot .a t ∧ t.tlb = (fun _ _ => none) ∧ t.pkru = 0 := by
  rw [ld.entered]
  exact entered (post := post) cert tables inactive key

#print axioms flush
end FormLang.Architecture.ServicePilotTickFlush
