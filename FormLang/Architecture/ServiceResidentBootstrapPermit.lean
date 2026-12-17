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
open ServiceResidentWipe
open Roundtrip (Port Ready Turn Session Safe Final records Leg)

theorem permit {ram x ie st d irq q s h} (a : Submit.Dispatch ram x ie st d irq q s h) :
    h.Valid ∧ s.r15 = h.enabled ∧ s.rx = h.bytes.length+2 := by
  obtain ⟨_, _, started, _, dec, _⟩ := a.source
  obtain ⟨_, pick⟩ := (Submit.reached started dec a.pc).1
  exact ⟨started.valid, pick.branch.r15.trans started.installed.mask,
    pick.branch.count.trans (congrArg (· + 2) started.rx)⟩

#print axioms permit

end FormLang.Architecture.ServiceResidentWitnessElf.Bootstrap
