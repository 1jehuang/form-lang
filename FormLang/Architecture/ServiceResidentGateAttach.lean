import FormLang.Architecture.ServiceResidentGateDefs
import FormLang.Architecture.ServiceResidentRelayContract

namespace FormLang.Architecture.ServiceResidentWitnessElf.Gate
open Backend.X64
open Dispatch.Low (Hit Stable touch)
open Sys.KReady.X64 (addr view)
open Sys.Kernel (CUR)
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

private theorem guard (ram : BootByteWalk.Bytes) :
    block (load resident ram) 0x11e550 93 = Scheduler.guardBytes.data.toList := by
  have code := Scheduler.linked.code
  simp only [Scheduler.windows, Bool.and_eq_true] at code
  rw [loaded ram _ _ (by decide) (by decide)]
  exact congrArg (fun b : ByteArray => b.data.toList) (eq_of_beq code.1.2)

/-- The linked guard survives every active relay cut, independently of the PC. -/
theorem attached {ram cpu plan x ie st d f q s rs} (boot : Startup.Run ram cpu plan x)
    (r : Relay.execute x ie st d f q = some (.active s,rs)) : Text (Enroll.machine s).m.mem := by
  obtain ⟨v,c⟩ := Relay.cut boot r
  obtain ⟨fixed,map,_⟩ := c.phase.view boot
  refine ⟨Eq.trans ?_ (guard ram)⟩
  unfold block
  apply congrArg List.ofFn
  funext i
  let a := 0x11e550
  have safe : Safe (a+i.val) := by
    constructor
    · unfold ServiceResidentDma.reserved; unfold a; omega
    · intro t
      cases t <;> simp only [ServicePilotDenied.TableByte, Sys.KBootPages.root] <;> unfold a <;> omega
  change Done.Bus.memory (.active s) (a+i.val) = _
  rw [c.state.state, map, Nonce.Shared.blend, ite_eq_left safe,
      fixed _ (by unfold Written Scanned; unfold a; omega)]
  apply ServicePlatformInitBytes.readback _ x
  exact boot.armed.high _ (by unfold a; omega)

#print axioms attached
end FormLang.Architecture.ServiceResidentWitnessElf.Gate
