import FormLang.Architecture.ServiceResidentDoneDefs
import FormLang.Architecture.ServiceResidentFabricObserve

namespace FormLang.Architecture.ServiceResidentWitnessElf.Done
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open ServicePilotLoadedRun (load installed)
open ServiceResidentPages (field)
open ServiceLoader (block block_eq)

private theorem window {b : ByteArray} (pages : ServiceResidentPages.check b)
    (size : 0x18c19 ≤ b.size) (base : field b 2 12 = 0x11e000)
    (extent : 0xc19 ≤ field b 2 16) (ram : BootByteWalk.Bytes)
    (a n : Nat) (lo : 0x11e989 ≤ a) (hi : a+n ≤ 0x11ec19) :
    block (load b ram) a n = (b.extract (a-0x106000) (a-0x106000+n)).data.toList := by
  have layout := (ServiceResidentPages.decoded pages).1
  rw [base] at layout
  refine block_eq (by omega) ?_
  intro j hj
  simp only [load,layout,List.foldl_cons,List.foldl_nil,installed]
  rw [ite_eq_right (by omega),ite_eq_left (by omega),ite_eq_left (by omega),
      show 0x18000+(a+j-0x11e000) = a-0x106000+j by omega]

private theorem loaded (ram : BootByteWalk.Bytes) (a n : Nat)
    (lo : 0x11e989 ≤ a) (hi : a+n ≤ 0x11ec19) :
    block (load resident ram) a n =
      (resident.extract (a-0x106000) (a-0x106000+n)).data.toList :=
  window resident_pages (by rw [resident_size]; decide)
    (by rw [field,residentView.le]; decide +kernel)
    (by rw [field,residentView.le]; decide +kernel) ram a n lo hi

private theorem magicWindow {b : ByteArray} (pages : ServiceResidentPages.check b)
    (size : 0x17d2 ≤ b.size) (extent : 0x7d2 ≤ field b 0 16)
    (base : field b 2 12 = 0x11e000) (ram : BootByteWalk.Bytes) :
    block (load b ram) 0x1007ce 4 = (b.extract 0x17ce (0x17ce+4)).data.toList := by
  have layout := (ServiceResidentPages.decoded pages).1
  rw [base] at layout
  refine block_eq (by omega) ?_
  intro j hj
  simp only [load,layout,List.foldl_cons,List.foldl_nil,installed]
  rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_left (by omega),ite_eq_left (by omega),
      show 0x1000+(0x1007ce+j-0x100000) = 0x17ce+j by omega]

private theorem magicBytes (ram : BootByteWalk.Bytes) :
    block (load resident ram) 0x1007ce 4 = "DONE".toUTF8.toList := by
  refine (magicWindow resident_pages (by rw [resident_size]; decide)
    (by rw [field,residentView.le]; decide +kernel)
    (by rw [field,residentView.le]; decide +kernel) ram).trans ?_
  rw [residentView.extract]
  decide +kernel

open ServiceResidentBus ServiceResidentWipe

private theorem framed {ram cpu plan x ie st d q s rs v} (boot : Startup.Run ram cpu plan x)
    (c : Enroll.Fabric.Cut ram x ie st d q (.header s) rs v)
    (a n : Nat) (range : (0x1007ce ≤ a ∧ a+n ≤ 0x1007d2) ∨
      (0x11e989 ≤ a ∧ a+n ≤ 0x11ec19)) :
    block (Prime.image s.base.m.mem) a n = block (load resident ram) a n := by
  unfold block
  apply congrArg List.ofFn
  funext i
  have safe : Safe (a+i.val) := by
    constructor
    · unfold ServiceResidentDma.reserved; omega
    · intro t
      cases t <;> simp only [ServicePilotDenied.TableByte, Sys.KBootPages.root] <;> omega
  change Enroll.Fabric.memory (.header s) (a+i.val) = _
  rw [c.state, Enroll.Fabric.memory_install c.frame.path, Nonce.Shared.blend, ite_eq_left safe,
      c.frame.fixed _ (by unfold Written Scanned; omega)]
  apply ServicePlatformInitBytes.readback _ x
  rcases range with low | high
  · exact Scrub.startup_low boot _ (by omega)
  · exact boot.armed.high _ (by omega)

/-- The fixed resident DONE code and literal survive every mixed cut at a live header. -/
theorem attached {ram cpu plan x ie st d q s rs} (boot : Startup.Run ram cpu plan x)
    (r : Enroll.Fabric.execute x ie st d q = some (.header s,rs)) : Text s.base.m.mem ∧
      ServiceLoader.block (Prime.image s.base.m.mem) 0x1007ce 4 = "DONE".toUTF8.toList := by
  obtain ⟨v,c⟩ := Enroll.Fabric.cut boot r
  refine ⟨⟨?_, ?_, ?_⟩, (framed boot c 0x1007ce 4 (by decide)).trans (magicBytes ram)⟩
  all_goals
    refine (framed boot c _ _ (by decide)).trans ?_
    rw [loaded ram _ _ (by decide) (by decide), residentView.extract]
    decide +kernel

#print axioms attached
end FormLang.Architecture.ServiceResidentWitnessElf.Done
