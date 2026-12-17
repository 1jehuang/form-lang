import FormLang.Architecture.ServiceResidentNotifyDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Notify
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Done (attempted wrote Delivered price)
open Sys.KResident (putLE Entry)
open ServicePilotLoadedRun (load installed)
open ServiceResidentPages (field)
open ServiceLoader (block block_eq)

private theorem first {b : ByteArray} (pages : ServiceResidentPages.check b)
    (size : 0x17d7 ≤ b.size) (extent : 0x7d7 ≤ field b 0 16)
    (base : field b 2 12 = 0x11e000) (ram : BootByteWalk.Bytes) :
    block (load b ram) 0x1007d3 4 = (b.extract 0x17d3 (0x17d3+4)).data.toList := by
  have layout := (ServiceResidentPages.decoded pages).1
  rw [base] at layout
  refine block_eq (by omega) ?_
  intro j hj
  simp only [load,layout,List.foldl_cons,List.foldl_nil,installed]
  rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
    ite_eq_left (by omega),ite_eq_left (by omega),
    show 0x1000+(0x1007d3+j-0x100000) = 0x17d3+j by omega]

private theorem loaded (ram : BootByteWalk.Bytes) :
    block (load resident ram) 0x1007d3 4 = "NEXT".toUTF8.toList := by
  refine (first resident_pages (by rw [resident_size]; decide)
    (by rw [field,residentView.le]; decide +kernel)
    (by rw [field,residentView.le]; decide +kernel) ram).trans ?_
  rw [residentView.extract]
  decide +kernel

open ServiceResidentBus ServiceResidentWipe

/-- The NEXT literal survives startup and every active relay cut. -/
theorem boot {ram cpu plan x ie st d f q s rs} (b : Startup.Run ram cpu plan x)
    (r : Relay.execute x ie st d f q = some (.active s,rs)) : Marker (Enroll.machine s).m.mem := by
  obtain ⟨v,c⟩ := Relay.cut b r
  obtain ⟨fixed,map,_⟩ := c.phase.view b
  refine Eq.trans ?_ (loaded ram)
  unfold block
  apply congrArg List.ofFn
  funext i
  let a := 0x1007d3+i.val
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

theorem initial {ram cpu plan x ie st d f q v rs h b y inputs bs t u n j last k}
    (b0 : Startup.Run ram cpu plan x)
    (r : Relay.execute x ie st d f q = some (.active v,rs))
    (a : Submit.Served ram x inputs h b bs t u n st j y v last k) :
    Marker (Enroll.machine y).m.mem := by
  refine Eq.trans ?_ (boot b0 r)
  unfold block
  apply congrArg List.ofFn
  funext i
  unfold Prime.image
  rw [(Refusal.common a).2 _ (by unfold Scheduler.Private; omega)]

#print axioms boot
#print axioms initial
end FormLang.Architecture.ServiceResidentWitnessElf.Notify
