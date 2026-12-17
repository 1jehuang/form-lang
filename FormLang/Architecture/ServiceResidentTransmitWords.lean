import FormLang.Architecture.ServiceResidentTransmitDefs
import FormLang.Architecture.ServiceResidentTransmitDigit

namespace FormLang.Architecture.ServiceResidentWitnessElf.Transmit
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)

theorem Field.length (w : Field) (v : XSt) : (w.bytes v).length = w.size := by
  cases w <;> simp [Field.bytes, Field.size, Sys.KResident.putLE_length]

theorem record (v : XSt) : bytes v fields = Answer.record v := by
  rfl

theorem length (v : XSt) : (Answer.record v).length = 35 := by
  rw [← record]
  simp [bytes, fields, Field.length, Field.size]

theorem Field.load (w : Field) (v : XSt) {k : Nat} (h : w.size = 8) (lt : k < 8)
    (hi : v.r 5 < 16) : Allowed v (w.addr v+k) ∧
    Prime.image v.m.mem (w.addr v+k) = ((w.bytes v)[k]?).getD 0 := by
  cases w <;> simp only [Field.size] at h <;> try contradiction
  all_goals
    refine ⟨?_, digit v.m.mem (a := Field.addr _ v) ?_ lt⟩ <;>
      simp only [Allowed, Field.addr] <;> omega

#print axioms Field.length
#print axioms record
#print axioms length
#print axioms Field.load

end FormLang.Architecture.ServiceResidentWitnessElf.Transmit
