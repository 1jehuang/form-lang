import FormLang.Architecture.ServiceResidentEchoBuffer

namespace FormLang.Architecture.ServiceResidentWitnessElf.Echo
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)

private theorem resumeFrame {st d : Status} {i r : Nat} (x : XSt) (t : Text x.m.mem)
    (p di limit mask : Nat) (sent : List UInt8) (ok : Bool) (ax cx dx : Nat) (z : Bool) :
    Trail st d (if ok then 6 else 5)
      (point ⟨x,0x11af60,p,0,di,limit,mask,sent⟩ (if ok then 0x11e14c else 0x11e10b) i r ax cx dx z)
      (point ⟨restored x,0x11af90,x.m.mem 0x11af70 % 2^64,0,di,x.m.mem 0x11af78 % 2^64,mask,sent⟩
        (x.m.mem 0x11af88 % 2^64) i r (if ok then 1 else 0) cx dx false) := by
  cases ok
  · refine logStep (at_11e10b t) rfl (by decide) rfl rfl ?_
    refine logStep (at_11e110 t) rfl (by decide) rfl trivial ?_
    refine logStep (at_11e112 t) rfl (by decide) rfl rfl ?_
    refine logStep (at_11e117 t) rfl (by decide) rfl trivial ?_
    refine logStep (at_11e11b t) rfl (by decide) rfl rfl ?_
    rfl
  · refine logStep (at_11e14c t) rfl (by decide) rfl rfl ?_
    refine logStep (at_11e151 t) rfl (by decide) rfl trivial ?_
    refine logStep (at_11e156 t) rfl (by decide) rfl trivial ?_
    refine logStep (at_11e112 t) rfl (by decide) rfl rfl ?_
    refine logStep (at_11e117 t) rfl (by decide) rfl trivial ?_
    refine logStep (at_11e11b t) rfl (by decide) rfl rfl ?_
    rfl

private theorem caller (w : Field) (sub : w ≠ .nonce) {st d : Status} {i r : Nat}
    (b : Core) (t : Text b.base.m.mem) (ok : Bool) (cx dx : Nat) :
    Trail st d 2 (point b w.ret i r (if ok then 1 else 0) cx dx false)
      (point b (if ok then w.test else 0x11e77c) i r (if ok then 1 else 0) cx dx (!ok)) := by
  cases w
  · contradiction
  · refine logStep (at_11eab2 t) rfl (by decide) rfl trivial ?_
    refine logStep (at_11eab4 t) rfl (by decide) rfl trivial ?_
    cases ok <;> simp only [Trail, act, point, Field.ret, Field.test,
      Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] <;> rfl
  · refine logStep (at_11eadd t) rfl (by decide) rfl trivial ?_
    refine logStep (at_11eadf t) rfl (by decide) rfl trivial ?_
    cases ok <;> simp only [Trail, act, point, Field.ret, Field.test,
      Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] <;> rfl

theorem back (w : Field) {c : Core} {st d : Status} {i r : Nat} {bs : List UInt8}
    (h : Ready c) (len : bs.length ≤ w.size) (ok : Bool) :
    At st d (w.back ok) (w.moved c bs) (if ok then w.reader.donePC else w.reader.failPC) i r
      (w.returned c bs) (if ok then w.test else 0x11e77c) i r := by
  by_cases sub : w = .nonce
  · subst w
    cases ok <;> exact At.idle _ _ _ _ _ _
  intro ax cx dx z
  refine ⟨if ok then 1 else 0,cx,dx,!ok,?_⟩
  have t := h.text_after len
  have u := resumeFrame (st := st) (d := d) (i := i) (r := r) _ t (w.addr + bs.length)
    w.addr (w.addr+w.size) c.mask c.sent ok ax cx dx z
  obtain ⟨bp,port,pc⟩ := h.saved sub bs
  rw [bp,port,pc,← h.sp] at u
  have v := caller w sub (st := st) (d := d) (i := i) (r := r) (w.returned c bs)
    (by rw [w.ret_mem]; exact t) ok cx dx
  rw [show w.back ok = (if ok then 6 else 5) + 2 by cases ok <;> simp [Field.back,sub]]
  cases w with
  | nonce => contradiction
  | number | owner => exact u.join v

#print axioms back
end FormLang.Architecture.ServiceResidentWitnessElf.Echo
