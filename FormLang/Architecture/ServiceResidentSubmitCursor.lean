import FormLang.Architecture.ServiceResidentSubmitRow
import FormLang.Architecture.ServiceResidentSubmitFree

namespace FormLang.Architecture.ServiceResidentWitnessElf.Submit
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident hiding store
open Enroll (S Core machine point)
open ServiceResidentPacked (store write base place)

open Traffic (Walk receive)
open ServiceResident.Raw (Follows)
variable {st d : Status} {m pos i j : Nat} {c u : Core} {x : XSt} {b : Batch}
  {ps : List (Nat × Bytes)}

/-- All pointers and ports are held across the variable length loop. -/
structure Slot (m pos : Nat) (c : Core) : Prop where
  text : Text c.base.m.mem
  bx : c.bx = 0x3fd
  data : c.r12 = 0x3f8
  mask : c.bp = m
  index : c.r9 = pos
  ptr : c.di = base pos+3
  flag : c.r10 = 0x600400+32*pos

/-- A prefix of the listed frames, not the first pos frames, has been
published. Unlisted owners still advance all three loop pointers. -/
structure Cursor (x : XSt) (b : Batch) (pos : Nat) (c : Core)
    (ps : List (Nat × Bytes)) : Prop extends Slot b.mask pos c where
  ids : ps.map Prod.fst = Enroll.remaining b.mask pos
  sizes : ∀ p ∈ ps, p.2.length ≤ 268
  done : ∃ fs, b.submitted = fs ++ frames ps ∧ c.base = mark (Intake.ingest x fs) b.mask pos

def siteAt (pos : Nat) := if pos = 16 then 0x11e53e else 0x11e4ce

theorem Slot.next (a : Slot m pos c) (lt : pos < 16) :
    At st d 5 c 0x11e529 i 0 (bump c) (siteAt (pos+1)) i 0 ∧ Slot m (pos+1) (bump c) := by
  have ptr := a.ptr
  have flag := a.flag
  unfold base at ptr
  have h := advance (i := i) (st := st) (d := d) (cx := 0) a.text
    (by rw [a.index]; exact lt) (by omega) (by omega)
  rw [a.index] at h
  exact ⟨h, h.text a.text,a.bx,a.data,a.mask,congrArg Nat.succ a.index,
    by change c.di+271 = 0x11c100+271*(pos+1)+3; omega,
    by change c.r10+32 = 0x600400+32*(pos+1); omega⟩

theorem Slot.branch (a : Slot m pos c) (lt : pos < 16) :
    At st d 2 c (siteAt pos) i 0 c (if Enroll.testBit m pos then 0x11e4d4 else 0x11e529) i 0 := by
  have h := test (st := st) (d := d) (i := i) (cx := 0) a.text
  rw [a.mask,a.index] at h
  rw [siteAt,ite_eq_right (Nat.ne_of_lt lt)]
  exact h

theorem Cursor.skip (a : Cursor x b pos c ps) (fit : b.mask < 2^16) (lt : pos < 16)
    (off : Enroll.testBit b.mask pos = false) :
    At st d 7 c (siteAt pos) i 0 (bump c) (siteAt (pos+1)) i 0 ∧
    Cursor x b (pos+1) (bump c) ps := by
  have test := a.branch (st := st) (d := d) (i := i) lt
  rw [off] at test
  obtain ⟨move,slot⟩ := a.next (st := st) (d := d) (i := i) lt
  obtain ⟨fs,split,done⟩ := a.done
  have ids := a.ids
  rw [Enroll.choose fit lt,off] at ids
  refine ⟨test.join move,slot,ids,a.sizes,fs,split,?_⟩
  rw [mark_step,off]
  exact done

#print axioms Slot.next
#print axioms Slot.branch
#print axioms Cursor.skip

end FormLang.Architecture.ServiceResidentWitnessElf.Submit
