import FormLang.Architecture.ServiceResidentSubmitDefs
import FormLang.Architecture.ServiceResidentInterleave

namespace FormLang.Architecture.ServiceResidentWitnessElf.Submit
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident hiding store
open Enroll (S Core machine point)
open ServiceResidentPacked (store write base place)
open ServicePilotLoadedRun (load installed)
open ServiceResidentPages (field)
open ServiceLoader (block block_eq)

private theorem window {b : ByteArray} (pages : ServiceResidentPages.check b)
    (size : 0x18805 ≤ b.size) (base : field b 2 12 = 0x11e000)
    (extent : 0x805 ≤ field b 2 16) (ram : BootByteWalk.Bytes)
    (a n : Nat) (lo : 0x11e4c0 ≤ a) (hi : a+n ≤ 0x11e805) :
    block (load b ram) a n = (b.extract (a-0x106000) (a-0x106000+n)).data.toList := by
  have layout := (ServiceResidentPages.decoded pages).1
  rw [base] at layout
  refine block_eq (by omega) ?_
  intro j hj
  simp only [load,layout,List.foldl_cons,List.foldl_nil,installed]
  rw [ite_eq_right (by omega),ite_eq_left (by omega),ite_eq_left (by omega),
      show 0x18000+(a+j-0x11e000) = a-0x106000+j by omega]

private theorem loaded (ram : BootByteWalk.Bytes) (a n : Nat)
    (lo : 0x11e4c0 ≤ a) (hi : a+n ≤ 0x11e805) :
    block (load resident ram) a n =
      (resident.extract (a-0x106000) (a-0x106000+n)).data.toList :=
  window resident_pages (by rw [resident_size]; decide)
    (by rw [field,residentView.le]; decide +kernel)
    (by rw [field,residentView.le]; decide +kernel) ram a n lo hi

open ServiceResidentBus ServiceResidentWipe

private theorem framed {ram cpu plan x ie st d f q s rs v} (boot : Startup.Run ram cpu plan x)
    (c : Done.Bus.Cut ram x ie st d f q (.active s) rs v)
    (a n : Nat) (lo : 0x11e4c0 ≤ a) (hi : a+n ≤ 0x11e805) :
    block (Prime.image s.base.m.mem) a n = block (load resident ram) a n := by
  unfold block
  apply congrArg List.ofFn
  funext i
  have safe : Safe (a+i.val) := by
    constructor
    · unfold ServiceResidentDma.reserved; omega
    · intro t
      cases t <;> simp only [ServicePilotDenied.TableByte, Sys.KBootPages.root] <;> omega
  change Done.Bus.memory (.active s) (a+i.val) = _
  rw [c.state, Done.Bus.memory_install boot c.frame.path, Nonce.Shared.blend, ite_eq_left safe,
      c.frame.fixed _ (by unfold Written Scanned; omega)]
  apply ServicePlatformInitBytes.readback _ x
  exact boot.armed.high _ (by omega)

/-- Both instruction blocks survive every active mixed cut in the fixed 64-bit projection. -/
theorem attached {ram cpu plan x ie st d f q s rs} (boot : Startup.Run ram cpu plan x)
    (r : Done.Bus.execute x ie st d f q = some (.active s,rs)) : Text s.base.m.mem := by
  obtain ⟨v,c⟩ := Done.Bus.cut boot r
  constructor <;> refine (framed boot c _ _ (by decide) (by decide)).trans ?_
  all_goals
    rw [loaded ram _ _ (by decide) (by decide), residentView.extract]
    decide +kernel

#print axioms attached
end FormLang.Architecture.ServiceResidentWitnessElf.Submit
