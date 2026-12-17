import FormLang.Architecture.ServiceResidentEchoCursor

namespace FormLang.Architecture.ServiceResidentWitnessElf.Echo
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)
variable {c : Core} {bs : List UInt8} {w : Field}

theorem Field.buffer (w : Field) (c : Core) (bs : List UInt8) :
    (w.moved c bs).base = fill (w.beginRead c).base w.addr bs := by cases w <;> rfl

theorem Field.ret_mem (w : Field) (c : Core) (bs : List UInt8) :
    (w.returned c bs).base.m.mem = (w.moved c bs).base.m.mem := by
  unfold Field.returned
  split
  · rfl
  · simp only [restored,touch]

private theorem compared_mem (w : Field) (x : XSt) : (w.compared x).m.mem = x.m.mem := by
  cases w <;> simp only [Field.compared,touch]

theorem Field.finished_mem (w : Field) (c : Core) (bs : List UInt8) (ok : Bool) :
    (w.finish c bs ok).base.m.mem = (w.moved c bs).base.m.mem := by
  unfold Field.finish
  split
  · rw [compared_mem,w.ret_mem]
  · exact w.ret_mem c bs

theorem Field.framed (w : Field) (c : Core) {bs : List UInt8} (len : bs.length ≤ w.size)
    (a : Nat) (lo : 0x11afe0 ≤ a) : (w.moved c bs).base.m.mem a = c.base.m.mem a := by
  have hi : w.addr + w.size ≤ 0x11afe0 := by cases w <;> decide
  rw [w.buffer,fill_frame _ _ _ _ (Or.inr (by omega))]
  cases w <;> simp only [Field.beginRead, ↓reduceIte, reduceCtorEq, Field.spill,
    Issue.put,touch,XSt.setM,X86.upd,ite_eq_right (by omega : a ≠ 0x11af70),
    ite_eq_right (by omega : a ≠ 0x11af78),ite_eq_right (by omega : a ≠ 0x11af88)]

theorem Ready.text_after (h : Ready c) (len : bs.length ≤ w.size) :
    Text (w.moved c bs).base.m.mem :=
  h.text.keep fun a lo _ => w.framed c len a (by omega)

/-- The two native reloads and RET read precisely the three words saved
by this invocation. Even a stopped helper has not overwritten them. -/
theorem Ready.saved (h : Ready c) (sub : w ≠ .nonce) (bs : List UInt8) :
    let y := (w.moved c bs).base
    y.m.mem 0x11af70 % 2^64 = c.bp ∧ y.m.mem 0x11af78 % 2^64 = c.r12 ∧
    y.m.mem 0x11af88 % 2^64 = w.ret := by
  have lo : 0x11af90 ≤ w.addr := by cases w <;> decide
  have ret : w.ret < 2^64 := by cases w <;> decide
  have bp : c.bp < 2^64 := Nat.lt_trans h.bp (by decide)
  have dx : c.r12 < 2^64 := by rw [h.port]; decide
  dsimp only
  rw [w.buffer, fill_frame _ _ _ _ (Or.inl (by omega : 0x11af70+8 ≤ w.addr)),
    fill_frame _ _ _ _ (Or.inl (by omega : 0x11af78+8 ≤ w.addr)),
    fill_frame _ _ _ _ (Or.inl (by omega : 0x11af88+8 ≤ w.addr)),
    Field.beginRead,ite_eq_right sub]
  simp [Field.spill,Issue.put,touch,XSt.setM,X86.upd,Nat.mod_eq_of_lt bp,
    Nat.mod_eq_of_lt dx,Nat.mod_eq_of_lt ret]

theorem Ready.finish (h : Ready c) (len : bs.length ≤ w.size) (ok : Bool) :
    Ready (w.finish c bs ok) := by
  refine ⟨by rw [Field.finished_mem]; exact h.text_after len,?_,?_,?_⟩
  · cases ok <;> cases w <;> exact h.sp
  · cases ok <;> cases w <;> exact h.bp
  · cases ok <;> cases w <;> exact h.port

theorem unchanged (f : Field) (c : Core) {bs : List UInt8} (len : bs.length ≤ f.size) (ok : Bool)
    (g : Field) : g.want (f.finish c bs ok) = g.want c := by
  cases g with
  | nonce | number => rw [Field.want,Field.finished_mem,f.framed c len _ (by decide)]; rfl
  | owner => cases ok <;> cases f <;> rfl

#print axioms Field.buffer
#print axioms Field.ret_mem
#print axioms Field.finished_mem
#print axioms Field.framed
#print axioms Ready.text_after
#print axioms Ready.saved
#print axioms Ready.finish
#print axioms unchanged

end FormLang.Architecture.ServiceResidentWitnessElf.Echo
