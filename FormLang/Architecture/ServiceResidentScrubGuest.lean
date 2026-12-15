import FormLang.Architecture.ServicePilotProbeCall
import FormLang.Architecture.ServicePilotRecordLink

namespace FormLang.Architecture.ServiceResidentWipe.Scrub
open ServicePilotCallerFrame (Saved before)
open ServicePilotEnter (request)
open ServicePilotNormal (guest)

private theorem staged_low {b x u} (saved : Saved x) (small : (request x).count ≤ 256)
    (a : Nat) (ha : a < 0x101000) : (guest b x u).m.mem a = x.m.mem a := by
  have off : ¬ ServicePilotKeptMasked.Masked a := by unfold ServicePilotKeptMasked.Masked; omega
  have keep : (guest b x u).m.mem a = (ServicePilotFrame.build (before x) (request x)).m.mem a :=
    ServicePilotIretReady.view_off off
  exact keep.trans ((ServicePilotRecordLink.build_frame _ _ small a (by omega)).trans
    (saved.below a (by omega) (by omega) (by omega)))

theorem guest_low {b q x scratch u} (started : ServicePilotNormal.Started b q x scratch u)
    (a : Nat) (ha : a < 0x101000) : (guest b x u).m.mem a = x.m.mem a := by
  have len := started.prepared.len.symm.trans started.entry.len
  exact staged_low started.saved (len ▸ started.entry.small : (request x).count ≤ 256) a ha

theorem entered_low {ram x v scratch u y} (e : ServicePilotProbeCall.Entered ram x v scratch u y)
    (a : Nat) (ha : a < 0x101000) : y.m.mem a = x.m.mem a := by
  have off : ServicePilotDeliveredAD.OffTables a := by
    intro t; cases t <;> simp only [ServicePilotDenied.TableByte, Sys.KBootPages.root] <;> omega
  exact (e.path.result.frame a off (by omega) (by omega)).trans
    (staged_low e.started.saved (by simp [request, e.input.len]) a ha)

end FormLang.Architecture.ServiceResidentWipe.Scrub
