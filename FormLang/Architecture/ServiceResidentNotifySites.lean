import FormLang.Architecture.ServiceResidentNotifyDecode

namespace FormLang.Architecture.ServiceResidentWitnessElf.Notify
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Done (attempted wrote Delivered price)
open Sys.KResident (putLE Entry)
variable {m : Prime.Mem} (c : Code m)
include c

local macro "notify_site" : tactic =>
  `(tactic| (rw [fetch, c _ _ (by decide) (by decide), residentView.extract]; decide +kernel))

theorem at_11eb26 : fetch m 0x11eb26 = some (.banner,5) := by
  notify_site

theorem at_11eb2b : fetch m 0x11eb2b = some (.common .limit,5) := by
  notify_site

theorem at_11eb30 : fetch m 0x11eb30 = some (.common (.jmp false 19),2) := by
  notify_site

theorem at_11eb32 : fetch m 0x11eb32 = some (.common .nop,6) := by
  notify_site

theorem at_11eb38 : fetch m 0x11eb38 = some (.common .testTx,2) := by
  notify_site

theorem at_11eb3a : fetch m 0x11eb3a = some (.common (.jne false 112),2) := by
  notify_site

theorem at_11eb3c : fetch m 0x11eb3c = some (.common .dec,3) := by
  notify_site

theorem at_11eb3f : fetch m 0x11eb3f = some (.common (.je true 1781),6) := by
  notify_site

theorem at_11eb45 : fetch m 0x11eb45 = some (.status3,2) := by
  notify_site

theorem at_11eb47 : fetch m 0x11eb47 = some (.common .input,1) := by
  notify_site

theorem at_11eb48 : fetch m 0x11eb48 = some (.common .testError,2) := by
  notify_site

theorem at_11eb4a : fetch m 0x11eb4a = some (.common (.je true 20),2) := by
  notify_site

theorem at_11eb4c : fetch m 0x11eb4c = some (.common (.jmp true 1793),5) := by
  notify_site

theorem at_11ebac : fetch m 0x11ebac = some (.common .bump,4) := by
  notify_site

theorem at_11ebb0 : fetch m 0x11ebb0 = some (.data12,3) := by
  notify_site

theorem at_11ebb3 : fetch m 0x11ebb3 = some (.common .load,4) := by
  notify_site

theorem at_11ebb7 : fetch m 0x11ebb7 = some (.common .output,1) := by
  notify_site

theorem at_11ebb8 : fetch m 0x11ebb8 = some (.cmpBanner,7) := by
  notify_site

theorem at_11ebbf : fetch m 0x11ebbf = some (.common (.jne true 154),6) := by
  notify_site

theorem at_11ebc5 : fetch m 0x11ebc5 = some (.common .count,5) := by
  notify_site

theorem at_11ebca : fetch m 0x11ebca = some (.common .limit,5) := by
  notify_site

theorem at_11ebcf : fetch m 0x11ebcf = some (.common (.jmp false 20),2) := by
  notify_site

theorem at_11ebd1 : fetch m 0x11ebd1 = some (.common .nop,7) := by
  notify_site

theorem at_11ebd8 : fetch m 0x11ebd8 = some (.common .testTx,2) := by
  notify_site

theorem at_11ebda : fetch m 0x11ebda = some (.common (.jne false 61),2) := by
  notify_site

theorem at_11ebdc : fetch m 0x11ebdc = some (.common .dec,3) := by
  notify_site

theorem at_11ebdf : fetch m 0x11ebdf = some (.common (.je true 1941),6) := by
  notify_site

theorem at_11ebe5 : fetch m 0x11ebe5 = some (.common .status,5) := by
  notify_site

theorem at_11ebea : fetch m 0x11ebea = some (.common .input,1) := by
  notify_site

theorem at_11ebeb : fetch m 0x11ebeb = some (.common .testError,2) := by
  notify_site

theorem at_11ebed : fetch m 0x11ebed = some (.common (.je true 23),2) := by
  notify_site

theorem at_11ebef : fetch m 0x11ebef = some (.common (.jmp true 1956),5) := by
  notify_site

theorem at_11ec19 : fetch m 0x11ec19 = some (.common .bump,4) := by
  notify_site

theorem at_11ec1d : fetch m 0x11ec1d = some (.common .data,5) := by
  notify_site

theorem at_11ec22 : fetch m 0x11ec22 = some (.common .load,4) := by
  notify_site

theorem at_11ec26 : fetch m 0x11ec26 = some (.common .output,1) := by
  notify_site

theorem at_11ec27 : fetch m 0x11ec27 = some (.common .cmpCount,7) := by
  notify_site

theorem at_11ec2e : fetch m 0x11ec2e = some (.common (.jne true 102),2) := by
  notify_site

theorem at_11ec30 : fetch m 0x11ec30 = some (.common (.jmp true 2071),5) := by
  notify_site

theorem at_11e41e : fetch m 0x11e41e = some (.lea,5) := by
  notify_site

theorem at_11e423 : fetch m 0x11e423 = some (.common .success,5) := by
  notify_site

#print axioms at_11eb26
#print axioms at_11eb2b
#print axioms at_11eb30
#print axioms at_11eb32
#print axioms at_11eb38
#print axioms at_11eb3a
#print axioms at_11eb3c
#print axioms at_11eb3f
#print axioms at_11eb45
#print axioms at_11eb47
#print axioms at_11eb48
#print axioms at_11eb4a
#print axioms at_11eb4c
#print axioms at_11ebac
#print axioms at_11ebb0
#print axioms at_11ebb3
#print axioms at_11ebb7
#print axioms at_11ebb8
#print axioms at_11ebbf
#print axioms at_11ebc5
#print axioms at_11ebca
#print axioms at_11ebcf
#print axioms at_11ebd1
#print axioms at_11ebd8
#print axioms at_11ebda
#print axioms at_11ebdc
#print axioms at_11ebdf
#print axioms at_11ebe5
#print axioms at_11ebea
#print axioms at_11ebeb
#print axioms at_11ebed
#print axioms at_11ebef
#print axioms at_11ec19
#print axioms at_11ec1d
#print axioms at_11ec22
#print axioms at_11ec26
#print axioms at_11ec27
#print axioms at_11ec2e
#print axioms at_11ec30
#print axioms at_11e41e
#print axioms at_11e423

end FormLang.Architecture.ServiceResidentWitnessElf.Notify
