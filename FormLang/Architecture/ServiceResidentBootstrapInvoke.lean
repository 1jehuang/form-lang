import FormLang.Architecture.ServiceResidentRoundtrip

namespace FormLang.Architecture.ServiceResidentWitnessElf.Bootstrap
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Packet (Code)
open Sys.KService (Bank)
open Sys.KResident (Header Batch Entry State play Store History play_history)
open Sys.KReady.Progress (Call Round Drain Fragment Invocation drain_play maskFlag)
open ServicePilotRecurring (counter)
open ServicePilotLiveDecode (bytes)
open Sys.KService (Request)
open Sys.KServiceSession (Frame)
open Repeat (Channels)
open Resume (Work Report)
open Circulate (Boundary Credit BatchRun Row End invoice)
open ServiceResidentWipe
open Roundtrip (Port Ready Turn Session Safe Final records Leg)

/-- Determinism fixes both CPU cuts in the resident projection. -/
theorem invoke {ram x h b st d s j y v}
    (a : Refill.Start ram x h 15 0 (Sys.KResident.bank h.accounts) s)
    (o : Submit.Opening ram x h b st d s j)
    (r : Submit.Loaded ram x h b st d s j y v) :
    Refill.Loaded ram x h 15 0 (Sys.KResident.bank h.accounts) s st d b j y v := by
  have input : Submit.ReadyRows h s.bp st d s.reads s.rx j b :=
    ⟨o.valid, o.bp.symm, o.status, o.input⟩
  obtain ⟨u, w, p⟩ := a.load input
  have hu : u = y := Option.some.inj (p.scan.front.run.symm.trans r.front.run)
  subst u
  have hw : w = v := Option.some.inj (p.scan.back.run.symm.trans r.back.run)
  exact hw ▸ p

#print axioms invoke

end FormLang.Architecture.ServiceResidentWitnessElf.Bootstrap
