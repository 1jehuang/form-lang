import FormLang.Architecture.ServiceResidentEnrollDefs
import FormLang.Architecture.ServiceResidentNonceText
import FormLang.Architecture.ServiceResidentPrime

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open ServicePilotLoadedRun (load installed)
open ServiceResidentPages (field)
open ServiceLoader (block block_eq)

private theorem window {b : ByteArray} (pages : ServiceResidentPages.check b)
    (size : 0x18428 ≤ b.size) (base : field b 2 12 = 0x11e000)
    (extent : 0x428 ≤ field b 2 16) (ram : BootByteWalk.Bytes)
    (a n : Nat) (lo : 0x11e265 ≤ a) (hi : a+n ≤ 0x11e428) :
    block (load b ram) a n = (b.extract (a-0x106000) (a-0x106000+n)).data.toList := by
  have layout := (ServiceResidentPages.decoded pages).1
  rw [base] at layout
  refine block_eq (by omega) ?_
  intro j hj
  simp only [load,layout,List.foldl_cons,List.foldl_nil,installed]
  rw [ite_eq_right (by omega),ite_eq_left (by omega),ite_eq_left (by omega),
      show 0x18000+(a+j-0x11e000) = a-0x106000+j by omega]

private theorem readyWindow {b : ByteArray} (pages : ServiceResidentPages.check b)
    (size : 0x17cd ≤ b.size) (extent : 0x7cd ≤ field b 0 16)
    (base : field b 2 12 = 0x11e000) (ram : BootByteWalk.Bytes) :
    block (load b ram) 0x1007c8 5 = (b.extract 0x17c8 (0x17c8+5)).data.toList := by
  have layout := (ServiceResidentPages.decoded pages).1
  rw [base] at layout
  refine block_eq (by omega) ?_
  intro j hj
  simp only [load,layout,List.foldl_cons,List.foldl_nil,installed]
  rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_left (by omega),ite_eq_left (by omega),
      show 0x1000+(0x1007c8+j-0x100000) = 0x17c8+j by omega]

private theorem loaded (ram : BootByteWalk.Bytes) (a n : Nat)
    (lo : 0x11e265 ≤ a) (hi : a+n ≤ 0x11e428) :
    block (load resident ram) a n =
      (resident.extract (a-0x106000) (a-0x106000+n)).data.toList :=
  window resident_pages (by rw [resident_size]; decide)
    (by rw [field,residentView.le]; decide +kernel)
    (by rw [field,residentView.le]; decide +kernel) ram a n lo hi

private theorem readyBytes (ram : BootByteWalk.Bytes) :
    block (load resident ram) 0x1007c8 5 = marker := by
  refine (readyWindow resident_pages (by rw [resident_size]; decide)
    (by rw [field,residentView.le]; decide +kernel)
    (by rw [field,residentView.le]; decide +kernel) ram).trans ?_
  rw [residentView.extract]
  decide +kernel

private theorem framed {ram cpu plan x m} (boot : Startup.Run ram cpu plan x)
    (p : Prime.Keeps x.m.mem m) (a n : Nat)
    (range : ∀ i : Fin n, a+i.val < 0x101000 ∨ 0x11e000 ≤ a+i.val ∧ a+i.val < 0x11f000) :
    block (Prime.image m) a n = block (load resident ram) a n := by
  unfold block
  apply congrArg List.ofFn
  funext i
  have h := range i
  unfold Prime.image
  rw [p _ (by unfold Prime.Allowed Scheduler.GP; omega)]
  apply ServicePlatformInitBytes.readback _ x
  rcases h with lo | hi
  · exact ServiceResidentWipe.Scrub.startup_low boot _ (by omega)
  · exact boot.armed.high _ (by omega)

/-- All linked windows in the same packed memory at the end of prime. -/
theorem attached {ram cpu plan x p} (boot : Startup.Run ram cpu plan x)
    (set : Prime.Setup x p) : Text p.mem := by
  obtain ⟨v,c⟩ := set.cuts 1419 (Nat.le_refl _)
  have eq := Option.some.inj (c.taken.symm.trans set.actual)
  subst v
  refine ⟨?_, ?_, ?_, ?_, ?_, (framed boot c.frame 0x1007c8 5 (by intro i; omega)).trans
    (readyBytes ram), (Hello.attached set).1.slot⟩
  all_goals
    refine (framed boot c.frame _ _ (by intro i; omega)).trans ?_
    rw [loaded ram _ _ (by decide) (by decide), residentView.extract]
    decide +kernel

#print axioms attached
end FormLang.Architecture.ServiceResidentWitnessElf.Enroll
