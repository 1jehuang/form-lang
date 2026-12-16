import FormLang.Architecture.ServiceResidentPrimePreserve
import FormLang.Architecture.ServiceResidentScrubBoot
import FormLang.Architecture.ServiceResidentPagesLoad
import FormLang.Architecture.ServicePlatformInitBytes

namespace FormLang.Architecture.ServiceResidentWitnessElf.Prime
open ServicePilotLoadedRun (load installed)
open ServiceResidentPages (field)
open ServiceLoader (block block_eq)

private theorem windows {b : ByteArray} (pages : ServiceResidentPages.check b)
    (size : 0x1821d ≤ b.size) (boot : 0x7c7 ≤ field b 0 16)
    (base : field b 2 12 = 0x11e000) (extent : 0x21d ≤ field b 2 16)
    (ram : BootByteWalk.Bytes) :
    block (load b ram) 0x1007c0 7 = (b.extract 0x17c0 (0x17c0+7)).data.toList ∧
    block (load b ram) 0x11e1e2 59 = (b.extract 0x181e2 (0x181e2+59)).data.toList := by
  have layout := (ServiceResidentPages.decoded pages).1
  rw [base] at layout
  constructor
  all_goals
    refine block_eq (by omega) ?_
    intro j hj
    simp only [load,layout,List.foldl_cons,List.foldl_nil,installed]
  · rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_left (by omega),ite_eq_left (by omega),
      show 0x1000+(0x1007c0+j-0x100000) = 0x17c0+j by omega]
  · rw [ite_eq_right (by omega),ite_eq_left (by omega),ite_eq_left (by omega),
      show 0x18000+(0x11e1e2+j-0x11e000) = 0x181e2+j by omega]

/-- Contiguous through the backward JNE, including padding and the failure return. -/
def greetingCode : List UInt8 :=
  [0xb9,0x40,0x42,0x0f,0x00,0xeb,0x10,0x0f,0x1f,0x80,0x00,0x00,0x00,0x00,
   0xa8,0x20,0x75,0x12,0x83,0xe9,0x01,0x74,0x0a,0xba,0xfd,0x03,0x00,0x00,0xec,
   0xa8,0x1e,0x74,0xed,0x31,0xc0,0xc3,0x48,0x83,0xc7,0x01,0xba,0xf8,0x03,0x00,0x00,
   0x0f,0xb6,0x47,0xff,0xee,0x48,0x81,0xff,0xc7,0x07,0x10,0x00,0x75,0xc5]

private theorem framed {ram cpu plan x m} (boot : Startup.Run ram cpu plan x)
    (p : Keeps x.m.mem m) (a n : Nat)
    (range : ∀ i : Fin n, a+i.val < 0x101000 ∨ 0x11e000 ≤ a+i.val ∧ a+i.val < 0x11f000) :
    block (image m) a n = block (load resident ram) a n := by
  unfold block
  apply congrArg List.ofFn
  funext i
  have h := range i
  unfold image
  rw [p _ (by unfold Allowed Scheduler.GP; omega)]
  apply ServicePlatformInitBytes.readback _ x
  rcases h with lo | hi
  · exact ServiceResidentWipe.Scrub.startup_low boot _ (by omega)
  · exact boot.armed.high _ (by omega)

private theorem bytes (ram : BootByteWalk.Bytes) :
    block (load resident ram) 0x1007c0 7 = "FORM16\n".toUTF8.toList ∧
    block (load resident ram) 0x11e1e2 59 = greetingCode := by
  obtain ⟨g,c⟩ := windows resident_pages (by rw [resident_size]; decide)
    (by rw [field,residentView.le]; decide +kernel)
    (by rw [field,residentView.le]; decide +kernel)
    (by rw [field,residentView.le]; decide +kernel) ram
  refine ⟨g.trans ?_, c.trans ?_⟩
  all_goals rw [residentView.extract]; decide +kernel

theorem greeting {ram cpu plan x m} (boot : Startup.Run ram cpu plan x) (p : Keeps x.m.mem m) :
    block (image m) 0x1007c0 7 = "FORM16\n".toUTF8.toList :=
  (framed boot p 0x1007c0 7 (by intro i; omega)).trans (bytes ram).1

theorem code {ram cpu plan x m} (boot : Startup.Run ram cpu plan x) (p : Keeps x.m.mem m) :
    block (image m) 0x11e1e2 greetingCode.length = greetingCode :=
  (framed boot p 0x11e1e2 59 (by intro i; omega)).trans (bytes ram).2

#print axioms greeting
#print axioms code
end FormLang.Architecture.ServiceResidentWitnessElf.Prime
