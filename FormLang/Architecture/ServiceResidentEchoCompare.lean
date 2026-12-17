import FormLang.Architecture.ServiceResidentEchoBuffer

namespace FormLang.Architecture.ServiceResidentWitnessElf.Echo
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)

private def hit (w : Field) (b : Core) : Bool := match w with
  | .nonce => b.base.m.mem 0x11afd0 % 2^64 == b.base.m.mem 0x11b408 % 2^64
  | .number => b.base.m.mem 0x11afd8 % 2^64 == b.base.m.mem 0x11b400 % 2^64
  | .owner => b.bp%256 == byte b.base 0x11afcb

set_option maxRecDepth 4096 in
private theorem cpu (w : Field) {b : Core} {st d : Status} {i r : Nat}
    (t : Text b.base.m.mem) (sp : b.sp = 0x11af90) :
    At st d w.tests b w.test i r {b with base := w.compared b.base}
      (if hit w b then w.next else 0x11e77c) i r := by
  obtain ⟨x,s,bp,si,di,p,m,o⟩ := b
  change s = 0x11af90 at sp
  subst s
  intro ax cx dx z
  cases w with
  | nonce =>
    simp only [Field.test]
    generalize e : hit .nonce _ = flag
    refine ⟨x.m.mem 0x11b408 % 2^64, cx, dx, flag, ?_⟩
    refine logStep (at_11ea94 t) rfl (by decide) rfl (by simp [Permit, point]) ?_
    simp only [act, point, Nat.reduceAdd, Nat.reduceSub]
    refine logStep (at_11ea9b t) rfl (by decide) rfl (Or.inl rfl) ?_
    refine logStep (at_11eaa0 t) rfl (by decide) rfl (trivial) ?_
    simp only [hit] at e
    simp only [Trail, act, stack, touch, Nat.reduceAdd, Nat.reducePow, Nat.reduceMod, e]
    cases flag <;> rfl
  | number =>
    simp only [Field.test]
    generalize e : hit .number _ = flag
    refine ⟨x.m.mem 0x11b400 % 2^64, cx, dx, flag, ?_⟩
    refine logStep (at_11eaba t) rfl (by decide) rfl (by simp [Permit, point]) ?_
    simp only [act, point, Nat.reduceAdd, Nat.reduceSub]
    refine logStep (at_11eac1 t) rfl (by decide) rfl (Or.inr rfl) ?_
    refine logStep (at_11eac6 t) rfl (by decide) rfl (trivial) ?_
    simp only [hit] at e
    simp only [Trail, act, stack, touch, Nat.reduceAdd, Nat.reducePow, Nat.reduceMod, e]
    cases flag <;> rfl
  | owner =>
    simp only [Field.test]
    generalize e : hit .owner _ = flag
    refine ⟨ax, cx, dx, flag, ?_⟩
    refine logStep (at_11eae5 t) rfl (by decide) rfl (rfl) ?_
    refine logStep (at_11eaea t) rfl (by decide) rfl (trivial) ?_
    simp only [hit] at e
    simp only [Trail, act, point, stack, touch, Nat.reduceAdd, Nat.reducePow, Nat.reduceMod, e]
    cases flag <;> rfl

private theorem matches_field (w : Field) (c : Core) {bs : List UInt8} (len : bs.length = w.size) :
    hit w (w.returned c bs) = true ↔ bs = w.want c := by
  cases w with
  | nonce =>
    simp only [hit, beq_iff_eq, Field.ret_mem, Field.framed .nonce c (Nat.le_of_eq len) 0x11b408 (by decide)]
    rw [Field.buffer]
    exact compare_fill (Field.nonce.beginRead c).base (p := 0x11afd0) (by decide) len (c.base.m.mem 0x11b408)
  | number =>
    simp only [hit, beq_iff_eq, Field.ret_mem, Field.framed .number c (Nat.le_of_eq len) 0x11b400 (by decide)]
    rw [Field.buffer]
    exact compare_fill (Field.number.beginRead c).base (p := 0x11afd8) (by decide) len (c.base.m.mem 0x11b400)
  | owner =>
    obtain ⟨v,rfl⟩ := List.length_eq_one_iff.mp len
    have read : byte (Field.owner.returned c [v]).base 0x11afcb = v.toNat := by
      unfold byte
      rw [Field.ret_mem, Field.buffer]
      exact ServiceResidentPacked.byte_store (touch (Field.owner.beginRead c).base 0x11afcb) 0x11afcb v
    rw [hit, beq_iff_eq, read]
    change c.bp.toUInt8.toNat = v.toNat ↔ [v] = [c.bp.toUInt8]
    rw [UInt8.toNat_inj, List.cons.injEq, eq_self, and_true, eq_comm]

theorem compare (w : Field) {c : Core} {st d : Status} {i r : Nat} {bs : List UInt8}
    (h : Ready c) (len : bs.length = w.size) :
    At st d w.tests (w.returned c bs) w.test i r (w.finish c bs true) (w.exitPC c bs true) i r := by
  have t : Text (w.returned c bs).base.m.mem := by rw [Field.ret_mem]; exact h.text_after (Nat.le_of_eq len)
  have sp : (w.returned c bs).sp = 0x11af90 := by cases w <;> exact h.sp
  simp only [Field.exitPC, true_and, ← matches_field w c len]
  exact cpu w t sp

#print axioms compare
end FormLang.Architecture.ServiceResidentWitnessElf.Echo
