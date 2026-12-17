import FormLang.Architecture.ServiceResidentNotifyDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Notify
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Done (attempted wrote Delivered price)
open Sys.KResident (putLE Entry)

theorem split {st i j ok ops count} (p : Traffic.Walk st i (Traffic.send (payload count)) j ok ops) :
    (Traffic.Walk st i (Traffic.send "NEXT".toUTF8.toList) j false ops ∧ ok = false ∧ ops.length < 4) ∨
    ∃ k ys, Traffic.Walk st i (Traffic.send "NEXT".toUTF8.toList) k true (Traffic.send "NEXT".toUTF8.toList) ∧
      Traffic.Walk st k (Traffic.send (putLE 8 count)) j ok ys ∧
      ops = Traffic.send "NEXT".toUTF8.toList ++ ys := by
  have len : "NEXT".toUTF8.toList.length = 4 := by decide +kernel
  simpa only [len] using Transmit.split (a := "NEXT".toUTF8.toList) (b := putLE 8 count) p

#print axioms split
end FormLang.Architecture.ServiceResidentWitnessElf.Notify
