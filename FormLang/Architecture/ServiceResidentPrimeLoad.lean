import FormLang.Architecture.ServiceResidentPrimeDefs
import FormLang.Architecture.ServiceResidentScrubBoot
import FormLang.Architecture.ServiceResidentPagesLoad
import FormLang.Architecture.ServicePlatformInitBytes

namespace FormLang.Architecture.ServiceResidentWitnessElf.Prime
open ServicePilotLoadedRun (load installed)
open ServiceResidentPages (field)
open ServiceLoader (block block_eq)

private theorem windows {b : ByteArray} (pages : ServiceResidentPages.check b)
    (size : 0x181e2 ≤ b.size) (boot : 0x3da ≤ field b 0 16)
    (base : field b 2 12 = 0x11e000) (extent : 0x1e2 ≤ field b 2 16)
    (ram : BootByteWalk.Bytes) :
    block (load b ram) 0x1003d5 5 = (b.extract 0x13d5 (0x13d5+5)).data.toList ∧
    block (load b ram) 0x11e160 130 = (b.extract 0x18160 (0x18160+130)).data.toList := by
  have layout := (ServiceResidentPages.decoded pages).1
  rw [base] at layout
  constructor
  all_goals
    refine block_eq (by omega) ?_
    intro j hj
    simp only [load,layout,List.foldl_cons,List.foldl_nil,installed]
  · rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_left (by omega),ite_eq_left (by omega),
      show 0x1000+(0x1003d5+j-0x100000) = 0x13d5+j by omega]
  · rw [ite_eq_right (by omega),ite_eq_left (by omega),ite_eq_left (by omega),
      show 0x18000+(0x11e160+j-0x11e000) = 0x18160+j by omega]

theorem loaded (ram : BootByteWalk.Bytes) : Text (ServicePilotLoadedRun.load resident ram) := by
  obtain ⟨c,e⟩ := windows resident_pages (by rw [resident_size]; decide)
    (by rw [field,residentView.le]; decide +kernel)
    (by rw [field,residentView.le]; decide +kernel)
    (by rw [field,residentView.le]; decide +kernel) ram
  refine ⟨c.trans ?_, e.trans ?_⟩
  all_goals rw [residentView.extract]; decide +kernel

theorem armed {ram cpu plan x} (boot : Startup.Run ram cpu plan x) : Text (image x.m.mem) := by
  have keep (p n : Nat) (range : ∀ i : Fin n, p+i.val < 0x101000 ∨ 0x11e000 ≤ p+i.val) :
      block (image x.m.mem) p n = block (load resident ram) p n := by
    unfold block
    apply congrArg List.ofFn
    funext i
    apply ServicePlatformInitBytes.readback _ x
    rcases range i with lo | hi
    · exact ServiceResidentWipe.Scrub.startup_low boot _ (by omega)
    · exact boot.armed.high _ (by omega)
  exact ⟨(keep _ _ (by intro i; omega)).trans (loaded ram).call,
    (keep _ _ (by intro i; omega)).trans (loaded ram).entry⟩

#print axioms loaded
#print axioms armed
end FormLang.Architecture.ServiceResidentWitnessElf.Prime
