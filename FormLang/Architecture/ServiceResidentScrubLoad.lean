import FormLang.Architecture.ServiceResidentPagesLoad
import FormLang.Architecture.ServiceResidentWitnessElf
import FormLang.Architecture.ServiceLoader
import FormLang.Architecture.ServiceResidentWipeCode

namespace FormLang.Architecture.ServiceResidentWipe.Scrub
open BootByteWalk (Bytes)
open ServiceResidentWitnessElf (resident_pages resident_size residentView checked_slice)
open ServiceResidentPages (field)
open ServicePilotLoadedRun (load installed)
open ServiceLoader (block block_eq)

variable {b : ByteArray} (pages : ServiceResidentPages.check b)
    (size : 0x180b3 ≤ b.size) (boot : 0x63d ≤ field b 0 16)
    (base : field b 2 12 = 0x11e000) (extent : 179 ≤ field b 2 16) (ram : Bytes)

include pages size boot base in
private theorem first (p off n : Nat) (lo : 0x100000 ≤ p) (hi : p+n ≤ 0x10063d)
      (eq : off = p-0xff000) :
      block (load b ram) p n =
        (b.extract off (off+n)).data.toList := by
  have layout := (ServiceResidentPages.decoded pages).1
  rw [base] at layout
  refine block_eq (by omega) ?_
  intro j hj
  simp only [load,layout,List.foldl_cons,List.foldl_nil,installed]
  rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
    ite_eq_left (by omega),ite_eq_left (by omega),
    show 0x1000+(p+j-0x100000) = off+j by omega]

include pages size base extent in
private theorem third : block (load b ram) 0x11e000 179 =
    (b.extract 0x18000 (0x18000+179)).data.toList := by
  have layout := (ServiceResidentPages.decoded pages).1
  rw [base] at layout
  refine block_eq (by omega) ?_
  intro j hj
  simp only [load,layout,List.foldl_cons,List.foldl_nil,installed]
  rw [ite_eq_right (by omega),ite_eq_left (by omega),ite_eq_left (by omega),Nat.add_sub_cancel_left]

private theorem windows {b : ByteArray} (pages : ServiceResidentPages.check b)
    (code : check b) (size : 0x180b3 ≤ b.size) (boot : 0x63d ≤ field b 0 16)
    (base : field b 2 12 = 0x11e000) (extent : 179 ≤ field b 2 16) (ram : Bytes) :
    let m := load b ram
    block m 0x1003da 14 = routeBytes.data.toList ∧
    block m 0x100629 20 = entryBytes.data.toList ∧
    block m 0x11e000 179 = wipeBytes.data.toList := by
  obtain ⟨r,e,w⟩ := checked code
  dsimp only
  simp only [← r,← e,← w, show 0x13e8 = 0x13da+14 by rfl,
    show 0x163d = 0x1629+20 by rfl, show 0x180b3 = 0x18000+179 by rfl]
  refine ⟨first pages size boot base ram 0x1003da 0x13da 14 (by decide) (by decide) rfl,
    first pages size boot base ram 0x100629 0x1629 20 (by decide) (by decide) rfl,
    third pages size base extent ram⟩

/-- Initial PT_LOAD projection only, before any runtime writes. -/
theorem loaded (ram : Bytes) :
    let m := load ServiceResidentWitnessElf.resident ram
    block m 0x1003da 14 = routeBytes.data.toList ∧
    block m 0x100629 20 = entryBytes.data.toList ∧
    block m 0x11e000 179 = wipeBytes.data.toList := by
  refine windows resident_pages ?_ (by rw [resident_size]; decide) ?_ ?_ ?_ ram
  · simp only [check, Bool.and_eq_true, checked_slice]
    decide +kernel
  all_goals rw [field,residentView.le]; decide +kernel

#print axioms loaded
end FormLang.Architecture.ServiceResidentWipe.Scrub
