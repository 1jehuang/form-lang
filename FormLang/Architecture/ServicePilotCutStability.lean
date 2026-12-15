import FormLang.Architecture.ServicePilotCutBytes
import FormLang.Architecture.ServicePilotStopConverse

namespace FormLang.Architecture.ServicePilotCutStability
open Sys.KServiceABI (Words)
open Sys.KServiceFraming (receive roundtrip)
open ServicePilotWireWindow (Bytes Block framed)
open ServicePilotWireStop (Cut Refused Reason)
open ServicePilotWireCut (Stopped Last received partialRx released)

variable {n : Nat} {w : Words} {bs : Bytes} {c : Cut} {log : List Block} {unread : Bytes}

private theorem replay (wire : Stopped n w bs c log unread) (suffix : Bytes)
    (ok : suffix = [] ∨ ServicePilotPollStop.waits c.reason = false) :
    Refused n w (received log ++ suffix) c ∧ Stopped n w (received log ++ suffix) c log suffix := by
  obtain ⟨rs,t,last,win,shape,ending⟩ := wire.shape
  have final : c.reason.atEnd t (received last ++ suffix) ∧ Last t c.reason last suffix := by
    generalize c.reason = why at ending ok ⊢
    cases ending with
    | @short xs cut =>
      obtain rfl := ok.resolve_right (by simp [ServicePilotPollStop.waits])
      refine ⟨?_,.short cut⟩
      cases xs <;> simpa only [Reason.atEnd,received,partialRx,List.flatMap_cons,
        List.flatMap_nil,List.append_nil] using cut
    | oversized over =>
      refine ⟨⟨suffix,?_⟩,.oversized over⟩
      simp [received,receive,Nat.not_le_of_lt over]
    | @missing p r ticket out =>
      obtain rfl := ok.resolve_right (by simp [ServicePilotPollStop.waits])
      refine ⟨?_,.missing out⟩
      simpa [Reason.atEnd,received,framed] using roundtrip p.val [] p.property
    | @wrong p r ticket e rest out bad =>
      refine ⟨⟨⟨suffix,?_⟩,bad⟩,.wrong out bad⟩
      simpa [received,framed] using roundtrip p.val (e :: suffix) p.property
  refine ⟨⟨wire.before,rs,t,_,win,?_,final.1⟩,
    ⟨wire.before,⟨rs,t,last,win,shape,final.2⟩,rfl,wire.output⟩⟩
  rw [shape,← (released win w.aSlots.toNat []).1]
  simp only [received,List.flatMap_append,List.append_assoc]

theorem consumed (wire : Stopped n w bs c log unread) : Refused n w (received log) c := by
  simpa only [List.append_nil] using (replay wire [] (.inl rfl)).1

/-- Only a decisive header or echo permits arbitrary replacement of the unread bytes. -/
theorem extend (wire : Stopped n w bs c log unread)
    (done : ServicePilotPollStop.waits c.reason = false) (suffix : Bytes) :
    Refused n w (received log ++ suffix) c ∧ Stopped n w (received log ++ suffix) c log suffix :=
  replay wire suffix (.inr done)

#print axioms consumed
#print axioms extend

end FormLang.Architecture.ServicePilotCutStability
