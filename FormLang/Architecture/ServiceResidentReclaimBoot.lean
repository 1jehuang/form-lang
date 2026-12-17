import FormLang.Architecture.ServiceResidentReclaimObject

namespace FormLang.Architecture.ServiceResidentWitnessElf.Reclaim
open Backend.X64
open Dispatch.Low (Hit Stable touch)
open Gate (S)
open Packet (Code)
open ServiceResidentReset (address Stack Warm Written Scan Ready AtRet Clean)
open ServicePilotLoadedRun (load installed)
open ServiceResidentPages (field)
open ServiceLoader (block block_eq)

private theorem first {b : ByteArray} (pages : ServiceResidentPages.check b)
    (size : 0x1724 ≤ b.size) (extent : 0x724 ≤ field b 0 16)
    (base : field b 2 12 = 0x11e000) (ram : BootByteWalk.Bytes) :
    block (load b ram) 0x1006c0 100 = (b.extract 0x16c0 (0x16c0+100)).data.toList := by
  have layout := (ServiceResidentPages.decoded pages).1
  rw [base] at layout
  refine block_eq (by omega) ?_
  intro j hj
  simp only [load,layout,List.foldl_cons,List.foldl_nil,installed]
  rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
    ite_eq_left (by omega),ite_eq_left (by omega),
    show 0x1000+(0x1006c0+j-0x100000) = 0x16c0+j by omega]

private theorem loaded (ram : BootByteWalk.Bytes) :
    block (load resident ram) 0x1006c0 100 = Scrub.resetBytes := by
  have eq := (ServiceResidentReset.linked ServiceResidentReset.resident_check).object
  rw [Scrub.reset_encodeAll] at eq
  refine (first resident_pages (by rw [resident_size]; decide)
    (by rw [field,residentView.le]; decide +kernel)
    (by rw [field,residentView.le]; decide +kernel) ram).trans ?_
  rw [show 0x16c0+100 = 0x1724 by rfl, ← Except.ok.inj eq]

open ServiceResidentBus ServiceResidentWipe

/-- The complete reset body survives startup and every active relay cut. -/
theorem boot {ram cpu plan x ie st d f q s rs} (b : Startup.Run ram cpu plan x)
    (r : Relay.execute x ie st d f q = some (.active s,rs)) : Object (Enroll.machine s).m.mem := by
  obtain ⟨v,c⟩ := Relay.cut b r
  obtain ⟨fixed,map,_⟩ := c.phase.view b
  refine Eq.trans ?_ (loaded ram)
  unfold block
  apply congrArg List.ofFn
  funext i
  let a := 0x1006c0+i.val
  have safe : Safe a := by
    unfold a
    constructor
    · unfold ServiceResidentDma.reserved; omega
    · intro t
      cases t <;> simp only [ServicePilotDenied.TableByte, Sys.KBootPages.root] <;> omega
  change Done.Bus.memory (.active s) a = _
  unfold a at safe ⊢
  rw [c.state.state, map, Nonce.Shared.blend, ite_eq_left safe,
      fixed _ (by unfold ServiceResidentWipe.Written Scanned; omega)]
  apply ServicePlatformInitBytes.readback _ x
  exact ServiceResidentWipe.Scrub.startup_low b _ (by omega)

#print axioms boot
end FormLang.Architecture.ServiceResidentWitnessElf.Reclaim
