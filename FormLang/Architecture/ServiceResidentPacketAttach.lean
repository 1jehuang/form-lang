import FormLang.Architecture.ServiceResidentPacketDefs
import FormLang.Architecture.ServiceResidentRelayContract

namespace FormLang.Architecture.ServiceResidentWitnessElf.Packet
open Backend.X64
open Dispatch.Low (touch)
open Scrub.Low (byte)
open Admission (slotLayout outer inner start octet)
open Gate (S)
open ServicePilotLoadedRun (load installed)
open ServiceResidentPages (field)
open ServiceLoader (block block_eq)

private theorem window {b : ByteArray} (pages : ServiceResidentPages.check b)
    (size : 0x18cef ≤ b.size) (base : field b 2 12 = 0x11e000)
    (extent : 0xcef ≤ field b 2 16) (ram : BootByteWalk.Bytes)
    (a n : Nat) (lo : 0x11e000 ≤ a) (hi : a+n ≤ 0x11ecef) :
    block (load b ram) a n = (b.extract (a-0x106000) (a-0x106000+n)).data.toList := by
  have layout := (ServiceResidentPages.decoded pages).1
  rw [base] at layout
  refine block_eq (by omega) ?_
  intro j hj
  simp only [load,layout,List.foldl_cons,List.foldl_nil,installed]
  rw [ite_eq_right (by omega),ite_eq_left (by omega),ite_eq_left (by omega),
      show 0x18000+(a+j-0x11e000) = a-0x106000+j by omega]

private theorem loaded (ram : BootByteWalk.Bytes) (a n : Nat)
    (lo : 0x11e000 ≤ a) (hi : a+n ≤ 0x11ecef) :
    block (load resident ram) a n =
      (resident.extract (a-0x106000) (a-0x106000+n)).data.toList :=
  window resident_pages (by rw [resident_size]; decide)
    (by rw [field,residentView.le]; decide +kernel)
    (by rw [field,residentView.le]; decide +kernel) ram a n lo hi

open ServiceResidentBus ServiceResidentWipe

/-- Every active relay cut preserves the file-backed controller window of PT_LOAD 2. -/
theorem attached {ram cpu plan x ie st d f q s rs} (boot : Startup.Run ram cpu plan x)
    (r : Relay.execute x ie st d f q = some (.active s,rs)) : Code (Enroll.machine s).m.mem := by
  obtain ⟨v,c⟩ := Relay.cut boot r
  obtain ⟨fixed,map,_⟩ := c.phase.view boot
  intro a n lo hi
  refine Eq.trans ?_ (loaded ram a n lo hi)
  unfold block
  apply congrArg List.ofFn
  funext i
  have safe : Safe (a+i.val) := by
    constructor
    · unfold ServiceResidentDma.reserved; omega
    · intro t
      cases t <;> simp only [ServicePilotDenied.TableByte, Sys.KBootPages.root] <;> omega
  change Done.Bus.memory (.active s) (a+i.val) = _
  rw [c.state.state, map, Nonce.Shared.blend, ite_eq_left safe,
      fixed _ (by unfold Written Scanned; omega)]
  apply ServicePlatformInitBytes.readback _ x
  exact boot.armed.high _ (by omega)

#print axioms attached
end FormLang.Architecture.ServiceResidentWitnessElf.Packet
