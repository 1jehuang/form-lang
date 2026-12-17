import FormLang.Architecture.ServiceResidentPermitDefs
import FormLang.Architecture.ServiceResidentPermitWindow
import FormLang.Architecture.ServiceResidentPermitPorts

namespace FormLang.Architecture.ServiceResidentWitnessElf.Permit
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Sys.KResident (putLE Entry)
open Sys.KReady.Progress (Call Round)
variable {ram f nonce st d j ops x e a v bank fs t n z}
variable {origin : XSt} {c : Call} {gs : List Entry} {y : XSt}
variable {u w : Status} {k : Nat}
variable {r : Notify.Row ram origin f nonce st d j ops x e c [] a v bank fs t n z} {irq : Mask.Supply}
variable {s : S} {b : Notify.Phase}
variable {enabled m lo hi : Nat} {q : S} {ie : Bool}

theorem Accepted.registers (h : Accepted r enabled u w irq k q) :
    q.pc = 0x11e4c0 ∧ q.cx = 0 ∧ q.bx = 0x3fd ∧ q.r12 = 0x3f8 ∧
    q.bp = requested a w ∧ q.base.r 13 = requested a w ∧ q.r15 = enabled ∧
    q.sp = 0x11af90 ∧ Submit.Text q.base.m.mem ∧ Prologue.Saved origin (machine q) := by
  obtain ⟨_, _, _, _, reader, live, pair, choice, _⟩ := h.arrival
  obtain ⟨pc, cx, bx, data, bp, mask, sp⟩ :=
    ports reader.ready.start choice (by rw [pair]; exact h.nonempty)
  exact ⟨pc, cx, bx, data, bp.trans pair, mask.trans pair, choice.branch.r15.trans live,
    sp, text reader.ready choice, saved reader.ready choice⟩

#print axioms Accepted.registers

end FormLang.Architecture.ServiceResidentWitnessElf.Permit
