import FormLang.Architecture.ServiceResidentEchoDecode
import FormLang.Architecture.ServiceResidentEchoText
import FormLang.Architecture.ServiceResidentScrubText

namespace FormLang.Architecture.ServiceResidentWitnessElf.Echo
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)
private theorem live {m pc a n xs op k} (block : ServiceLoader.block (Prime.image m) a n = xs)
    (lo : a ≤ pc) (hi : pc+k ≤ a+n) (width : k ≤ 12)
    (fixed : ∀ tail, decode (((xs.drop (pc-a)).take k) ++ tail) = some (op,k)) :
    fetch m pc = some (op,k) := by
  obtain ⟨tail, h⟩ := ServiceResidentWipe.Scrub.window block lo hi width
  unfold fetch
  rw [h]
  exact fixed tail

local macro "linked_ack " b:term : tactic =>
  `(tactic| exact live $b (by decide) (by decide) (by decide) (fun _ => rfl))

theorem at_11e0c0 {m} (t : Text m) : fetch m 0x11e0c0 = some (.down, 4) := by
  linked_ack t.reader

theorem at_11e0c4 {m} (t : Text m) : fetch m 0x11e0c4 = some (.save12, 5) := by
  linked_ack t.reader

theorem at_11e0c9 {m} (t : Text m) : fetch m 0x11e0c9 = some (.end, 4) := by
  linked_ack t.reader

theorem at_11e0cd {m} (t : Text m) : fetch m 0x11e0cd = some (.testLength, 3) := by
  linked_ack t.reader

theorem at_11e0d0 {m} (t : Text m) : fetch m 0x11e0d0 = some (.je false 127, 2) := by
  linked_ack t.reader

theorem at_11e0d2 {m} (t : Text m) : fetch m 0x11e0d2 = some (.saveBP, 5) := by
  linked_ack t.reader

theorem at_11e0d7 {m} (t : Text m) : fetch m 0x11e0d7 = some (.mode, 2) := by
  linked_ack t.reader

theorem at_11e0d9 {m} (t : Text m) : fetch m 0x11e0d9 = some (.dest, 3) := by
  linked_ack t.reader

theorem at_11e0dc {m} (t : Text m) : fetch m 0x11e0dc = some (.status, 5) := by
  linked_ack t.reader

theorem at_11e0e1 {m} (t : Text m) : fetch m 0x11e0e1 = some (.input, 1) := by
  linked_ack t.reader

theorem at_11e0e2 {m} (t : Text m) : fetch m 0x11e0e2 = some (.error, 2) := by
  linked_ack t.reader

theorem at_11e0e4 {m} (t : Text m) : fetch m 0x11e0e4 = some (.jne false 37, 2) := by
  linked_ack t.reader

theorem at_11e0e6 {m} (t : Text m) : fetch m 0x11e0e6 = some (.ready, 2) := by
  linked_ack t.reader

theorem at_11e0e8 {m} (t : Text m) : fetch m 0x11e0e8 = some (.jne false 78, 2) := by
  linked_ack t.reader

theorem at_11e0ea {m} (t : Text m) : fetch m 0x11e0ea = some (.limit, 5) := by
  linked_ack t.reader

theorem at_11e0ef {m} (t : Text m) : fetch m 0x11e0ef = some (.idle, 2) := by
  linked_ack t.reader

theorem at_11e0f1 {m} (t : Text m) : fetch m 0x11e0f1 = some (.je false 19, 2) := by
  linked_ack t.reader

theorem at_11e0f3 {m} (t : Text m) : fetch m 0x11e0f3 = some (.jmp false 47, 2) := by
  linked_ack t.reader

theorem at_11e0f5 {m} (t : Text m) : fetch m 0x11e0f5 = some (.nop, 3) := by
  linked_ack t.reader

theorem at_11e0f8 {m} (t : Text m) : fetch m 0x11e0f8 = some (.status, 5) := by
  linked_ack t.reader

theorem at_11e0fd {m} (t : Text m) : fetch m 0x11e0fd = some (.input, 1) := by
  linked_ack t.reader

theorem at_11e0fe {m} (t : Text m) : fetch m 0x11e0fe = some (.error, 2) := by
  linked_ack t.reader

theorem at_11e100 {m} (t : Text m) : fetch m 0x11e100 = some (.jne false 9, 2) := by
  linked_ack t.reader

theorem at_11e102 {m} (t : Text m) : fetch m 0x11e102 = some (.ready, 2) := by
  linked_ack t.reader

theorem at_11e104 {m} (t : Text m) : fetch m 0x11e104 = some (.jne false 50, 2) := by
  linked_ack t.reader

theorem at_11e106 {m} (t : Text m) : fetch m 0x11e106 = some (.dec, 3) := by
  linked_ack t.reader

theorem at_11e109 {m} (t : Text m) : fetch m 0x11e109 = some (.jne true 19, 2) := by
  linked_ack t.reader

theorem at_11e10b {m} (t : Text m) : fetch m 0x11e10b = some (.restoreBP, 5) := by
  linked_ack t.reader

theorem at_11e110 {m} (t : Text m) : fetch m 0x11e110 = some (.fail, 2) := by
  linked_ack t.reader

theorem at_11e112 {m} (t : Text m) : fetch m 0x11e112 = some (.restore12, 5) := by
  linked_ack t.reader

theorem at_11e117 {m} (t : Text m) : fetch m 0x11e117 = some (.up, 4) := by
  linked_ack t.reader

theorem at_11e11b {m} (t : Text m) : fetch m 0x11e11b = some (.ret, 1) := by
  linked_ack t.reader

theorem at_11e138 {m} (t : Text m) : fetch m 0x11e138 = some (.bumpBP, 4) := by
  linked_ack t.body

theorem at_11e13c {m} (t : Text m) : fetch m 0x11e13c = some (.data, 5) := by
  linked_ack t.body

theorem at_11e141 {m} (t : Text m) : fetch m 0x11e141 = some (.input, 1) := by
  linked_ack t.body

theorem at_11e142 {m} (t : Text m) : fetch m 0x11e142 = some (.clear, 2) := by
  linked_ack t.body

theorem at_11e144 {m} (t : Text m) : fetch m 0x11e144 = some (.storeBP, 3) := by
  linked_ack t.body

theorem at_11e147 {m} (t : Text m) : fetch m 0x11e147 = some (.cmpBP, 3) := by
  linked_ack t.body

theorem at_11e14a {m} (t : Text m) : fetch m 0x11e14a = some (.jne true 112, 2) := by
  linked_ack t.body

theorem at_11e14c {m} (t : Text m) : fetch m 0x11e14c = some (.restoreBP, 5) := by
  linked_ack t.body

theorem at_11e151 {m} (t : Text m) : fetch m 0x11e151 = some (.one, 5) := by
  linked_ack t.body

theorem at_11e156 {m} (t : Text m) : fetch m 0x11e156 = some (.jmp true 70, 2) := by
  linked_ack t.body

theorem at_11ea31 {m} (t : Text m) : fetch m 0x11ea31 = some (.destN, 5) := by
  linked_ack t.inline

theorem at_11ea36 {m} (t : Text m) : fetch m 0x11ea36 = some (.endN, 5) := by
  linked_ack t.inline

theorem at_11ea3b {m} (t : Text m) : fetch m 0x11ea3b = some (.limit, 5) := by
  linked_ack t.inline

theorem at_11ea40 {m} (t : Text m) : fetch m 0x11ea40 = some (.jmp false 13, 2) := by
  linked_ack t.inline

theorem at_11ea42 {m} (t : Text m) : fetch m 0x11ea42 = some (.ready, 2) := by
  linked_ack t.inline

theorem at_11ea44 {m} (t : Text m) : fetch m 0x11ea44 = some (.jne false 60, 2) := by
  linked_ack t.inline

theorem at_11ea46 {m} (t : Text m) : fetch m 0x11ea46 = some (.dec, 3) := by
  linked_ack t.inline

theorem at_11ea49 {m} (t : Text m) : fetch m 0x11ea49 = some (.je true 723, 6) := by
  linked_ack t.inline

theorem at_11ea4f {m} (t : Text m) : fetch m 0x11ea4f = some (.status, 5) := by
  linked_ack t.inline

theorem at_11ea54 {m} (t : Text m) : fetch m 0x11ea54 = some (.input, 1) := by
  linked_ack t.inline

theorem at_11ea55 {m} (t : Text m) : fetch m 0x11ea55 = some (.error, 2) := by
  linked_ack t.inline

theorem at_11ea57 {m} (t : Text m) : fetch m 0x11ea57 = some (.je true 23, 2) := by
  linked_ack t.inline

theorem at_11ea59 {m} (t : Text m) : fetch m 0x11ea59 = some (.jmp true 738, 5) := by
  linked_ack t.inline

theorem at_11ea82 {m} (t : Text m) : fetch m 0x11ea82 = some (.bumpDI, 4) := by
  linked_ack t.check

theorem at_11ea86 {m} (t : Text m) : fetch m 0x11ea86 = some (.data, 5) := by
  linked_ack t.check

theorem at_11ea8b {m} (t : Text m) : fetch m 0x11ea8b = some (.input, 1) := by
  linked_ack t.check

theorem at_11ea8c {m} (t : Text m) : fetch m 0x11ea8c = some (.storeDI, 3) := by
  linked_ack t.check

theorem at_11ea8f {m} (t : Text m) : fetch m 0x11ea8f = some (.cmpDI, 3) := by
  linked_ack t.check

theorem at_11ea92 {m} (t : Text m) : fetch m 0x11ea92 = some (.jne true 89, 2) := by
  linked_ack t.check

theorem at_11ea94 {m} (t : Text m) : fetch m 0x11ea94 = some (.fetchWord 13971, 7) := by
  linked_ack t.check

theorem at_11ea9b {m} (t : Text m) : fetch m 0x11ea9b = some (.compare 64, 5) := by
  linked_ack t.check

theorem at_11eaa0 {m} (t : Text m) : fetch m 0x11eaa0 = some (.jne true 810, 6) := by
  linked_ack t.check

theorem at_11eaa6 {m} (t : Text m) : fetch m 0x11eaa6 = some (.zero, 2) := by
  linked_ack t.check

theorem at_11eaa8 {m} (t : Text m) : fetch m 0x11eaa8 = some (.eight, 5) := by
  linked_ack t.check

theorem at_11eaad {m} (t : Text m) : fetch m 0x11eaad = some (.call true 2546, 5) := by
  linked_ack t.check

theorem at_11eab2 {m} (t : Text m) : fetch m 0x11eab2 = some (.testAX, 2) := by
  linked_ack t.check

theorem at_11eab4 {m} (t : Text m) : fetch m 0x11eab4 = some (.je true 830, 6) := by
  linked_ack t.check

theorem at_11eaba {m} (t : Text m) : fetch m 0x11eaba = some (.fetchWord 14017, 7) := by
  linked_ack t.check

theorem at_11eac1 {m} (t : Text m) : fetch m 0x11eac1 = some (.compare 72, 5) := by
  linked_ack t.check

theorem at_11eac6 {m} (t : Text m) : fetch m 0x11eac6 = some (.jne true 848, 6) := by
  linked_ack t.check

theorem at_11eacc {m} (t : Text m) : fetch m 0x11eacc = some (.zero, 2) := by
  linked_ack t.check

theorem at_11eace {m} (t : Text m) : fetch m 0x11eace = some (.destO, 5) := by
  linked_ack t.check

theorem at_11ead3 {m} (t : Text m) : fetch m 0x11ead3 = some (.size, 5) := by
  linked_ack t.check

theorem at_11ead8 {m} (t : Text m) : fetch m 0x11ead8 = some (.call true 2589, 5) := by
  linked_ack t.check

theorem at_11eadd {m} (t : Text m) : fetch m 0x11eadd = some (.testAX, 2) := by
  linked_ack t.check

theorem at_11eadf {m} (t : Text m) : fetch m 0x11eadf = some (.je true 873, 6) := by
  linked_ack t.check

theorem at_11eae5 {m} (t : Text m) : fetch m 0x11eae5 = some (.compareOwner, 5) := by
  linked_ack t.check

theorem at_11eaea {m} (t : Text m) : fetch m 0x11eaea = some (.jne true 884, 6) := by
  linked_ack t.check

theorem at_11eaf0 {m} (t : Text m) : fetch m 0x11eaf0 = some (.one, 5) := by
  linked_ack t.check

theorem at_11eaf5 {m} (t : Text m) : fetch m 0x11eaf5 = some (.owner, 2) := by
  linked_ack t.check

theorem at_11eaf7 {m} (t : Text m) : fetch m 0x11eaf7 = some (.shift, 2) := by
  linked_ack t.check

theorem at_11eaf9 {m} (t : Text m) : fetch m 0x11eaf9 = some (.invert, 2) := by
  linked_ack t.check

theorem at_11eafb {m} (t : Text m) : fetch m 0x11eafb = some (.remove, 4) := by
  linked_ack t.check

theorem at_11eaff {m} (t : Text m) : fetch m 0x11eaff = some (.jne true 1476, 6) := by
  linked_ack t.check

#print axioms at_11e0c0
#print axioms at_11e0c4
#print axioms at_11e0c9
#print axioms at_11e0cd
#print axioms at_11e0d0
#print axioms at_11e0d2
#print axioms at_11e0d7
#print axioms at_11e0d9
#print axioms at_11e0dc
#print axioms at_11e0e1
#print axioms at_11e0e2
#print axioms at_11e0e4
#print axioms at_11e0e6
#print axioms at_11e0e8
#print axioms at_11e0ea
#print axioms at_11e0ef
#print axioms at_11e0f1
#print axioms at_11e0f3
#print axioms at_11e0f5
#print axioms at_11e0f8
#print axioms at_11e0fd
#print axioms at_11e0fe
#print axioms at_11e100
#print axioms at_11e102
#print axioms at_11e104
#print axioms at_11e106
#print axioms at_11e109
#print axioms at_11e10b
#print axioms at_11e110
#print axioms at_11e112
#print axioms at_11e117
#print axioms at_11e11b
#print axioms at_11e138
#print axioms at_11e13c
#print axioms at_11e141
#print axioms at_11e142
#print axioms at_11e144
#print axioms at_11e147
#print axioms at_11e14a
#print axioms at_11e14c
#print axioms at_11e151
#print axioms at_11e156
#print axioms at_11ea31
#print axioms at_11ea36
#print axioms at_11ea3b
#print axioms at_11ea40
#print axioms at_11ea42
#print axioms at_11ea44
#print axioms at_11ea46
#print axioms at_11ea49
#print axioms at_11ea4f
#print axioms at_11ea54
#print axioms at_11ea55
#print axioms at_11ea57
#print axioms at_11ea59
#print axioms at_11ea82
#print axioms at_11ea86
#print axioms at_11ea8b
#print axioms at_11ea8c
#print axioms at_11ea8f
#print axioms at_11ea92
#print axioms at_11ea94
#print axioms at_11ea9b
#print axioms at_11eaa0
#print axioms at_11eaa6
#print axioms at_11eaa8
#print axioms at_11eaad
#print axioms at_11eab2
#print axioms at_11eab4
#print axioms at_11eaba
#print axioms at_11eac1
#print axioms at_11eac6
#print axioms at_11eacc
#print axioms at_11eace
#print axioms at_11ead3
#print axioms at_11ead8
#print axioms at_11eadd
#print axioms at_11eadf
#print axioms at_11eae5
#print axioms at_11eaea
#print axioms at_11eaf0
#print axioms at_11eaf5
#print axioms at_11eaf7
#print axioms at_11eaf9
#print axioms at_11eafb
#print axioms at_11eaff

end FormLang.Architecture.ServiceResidentWitnessElf.Echo
