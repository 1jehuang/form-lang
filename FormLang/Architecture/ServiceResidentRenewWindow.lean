import FormLang.Architecture.ServiceResidentRenewDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Renew
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Sys.KResident (putLE Entry)

theorem remains {ram nonce count bank fs idx mask} {s v : S}
    (live : Controller.Live ram nonce count bank fs (machine s))
    (ring : Scheduler.Table (machine s) idx mask) (clean : Controller.CleanStage (machine s))
    (m : Mask.Keeps s.base v.base) (sp : v.sp = 0x11af90) :
    Controller.Live ram nonce count bank fs (machine v) ∧
    Scheduler.Table (machine v) idx mask ∧ Controller.CleanStage (machine v) := by
  have keep (p : Nat) (out : Mask.Away p) : (machine v).m.mem p = (machine s).m.mem p := m p out
  have stack : (machine v).r RSP = 0x11af90 := sp
  refine ⟨⟨stack, live.ready.transport (stack.trans live.sp.symm) ?_, live.held.transport ?_,
    live.pending.transport ?_, (keep _ (by unfold Mask.Away; decide)).trans live.seq,
    (keep _ (by unfold Mask.Away; decide)).trans live.boot, live.fresh.transport ?_⟩,
    ring.transport ?_, ?_⟩
  · exact fun p hi => keep p (by unfold Mask.Away; omega)
  · exact fun p lo hi => keep p (by unfold Mask.Away; omega)
  · exact fun p lo hi => keep p (by unfold Mask.Away; omega)
  · exact fun p region => keep p (by unfold Mask.Away; omega)
  · exact fun p gp => keep p (by unfold Scheduler.GP at gp; unfold Mask.Away; omega)
  · intro p lo hi
    rw [← clean p lo hi, Scrub.Low.byte, Scrub.Low.byte, keep _ (by unfold Mask.Away cell; omega)]

#print axioms remains
end FormLang.Architecture.ServiceResidentWitnessElf.Renew
