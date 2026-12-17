import FormLang.Architecture.ServiceResidentNotifySites
import FormLang.Architecture.ServiceResidentNotifyRun
import FormLang.Architecture.ServiceResidentNotifyBytes

namespace FormLang.Architecture.ServiceResidentWitnessElf.Notify
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Done (attempted wrote Delivered price)
open Sys.KResident (putLE Entry)

variable {st : Status} {c : Core} {i cx : Nat}

theorem emit (w : Field) {count k : Nat} (t : Ready c)
    (data : Content c.base.m.mem count) (pos : c.si = w.base+k) (lt : k < w.size) :
    At st 6 c w.emit i cx (wrote c (((w.bytes count)[k]?).getD 0)) (w.afterByte k) i cx := by
  let bumped := (c.si+1)%2^64
  have width : c.si+1 < 2^64 := by
    cases w <;> simp only [Field.base, Field.size] at pos lt <;> omega
  have inc : bumped = c.si+1 := Nat.mod_eq_of_lt width
  have addr : Enroll.prev bumped = w.base+k := by
    unfold Enroll.prev
    rw [inc, show c.si+1+2^64-1 = c.si+2^64 by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : c.si < 2^64), pos]
  have permit : (0x1007d3 ≤ Enroll.prev bumped ∧ Enroll.prev bumped < 0x1007d7) ∨
      (0x11b400 ≤ Enroll.prev bumped ∧ Enroll.prev bumped < 0x11b408) := by
    rw [addr]
    cases w <;> simp only [Field.base, Field.size] at lt ⊢ <;> omega
  have byte := (congrArg (Prime.image c.base.m.mem) addr).trans (data.byte w lt)
  have low (b : UInt8) : b.toNat.toUInt8 = b := by
    have h := Hello.low 0 b
    simp only [Hello.sampled, Nat.zero_div, Nat.zero_mul, Nat.zero_add] at h
    exact h
  have flag : (bumped == w.base+w.size) = decide (k+1 = w.size) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, inc, pos, Nat.add_assoc, Nat.add_left_cancel_iff]
  intro ax dx z f
  refine ⟨(((w.bytes count)[k]?).getD 0).toNat, 0x3f8, decide (k+1 = w.size), f, ?_⟩
  unfold bumped at flag byte inc
  cases w
  · change ((c.si+1)%2^64 == 0x1007d7) = decide (k+1 = 4) at flag
    refine logStep (at_11ebac t.code) rfl (by decide) rfl trivial ?_
    refine logStep (at_11ebb0 t.code) rfl (by decide) rfl trivial ?_
    refine logStep (at_11ebb3 t.code) rfl (by decide) rfl permit ?_
    refine logStep (at_11ebb7 t.code) rfl (by decide)
      (by simp only [port, Done.port, act, Done.act, point, t.tx]; rfl) trivial ?_
    refine logStep (at_11ebb8 t.code) rfl (by decide) rfl trivial ?_
    refine logStep (at_11ebbf t.code) rfl (by decide) rfl trivial ?_
    simp only [Trail, act, Done.act, point, t.tx, wrote, Field.afterByte]
    simp only [flag, byte, low, decide_eq_true_eq, Field.size]
    rw [inc]
    split <;> rename_i h <;> simp only [h, ↓reduceIte] <;> rfl
  · change ((c.si+1)%2^64 == 0x11b408) = decide (k+1 = 8) at flag
    refine logStep (at_11ec19 t.code) rfl (by decide) rfl trivial ?_
    refine logStep (at_11ec1d t.code) rfl (by decide) rfl trivial ?_
    refine logStep (at_11ec22 t.code) rfl (by decide) rfl permit ?_
    refine logStep (at_11ec26 t.code) rfl (by decide) rfl trivial ?_
    refine logStep (at_11ec27 t.code) rfl (by decide) rfl trivial ?_
    refine logStep (at_11ec2e t.code) rfl (by decide) rfl trivial ?_
    simp only [Trail, act, Done.act, point, wrote, Field.afterByte]
    simp only [flag, byte, low, decide_eq_true_eq, Field.size]
    rw [inc]
    split <;> rename_i h <;> simp only [h, ↓reduceIte] <;> rfl

#print axioms emit

end FormLang.Architecture.ServiceResidentWitnessElf.Notify
