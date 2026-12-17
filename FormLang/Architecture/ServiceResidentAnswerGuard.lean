import FormLang.Architecture.ServiceResidentAnswerTest
import FormLang.Architecture.ServiceResidentAnswerEncode
import FormLang.Architecture.ServiceResidentAnswerReady

namespace FormLang.Architecture.ServiceResidentWitnessElf.Answer
open Backend.X64
open Dispatch.Low (touch)
open Gate (S)
open Packet (Code)
open Scrub.Low (byte)
open ServiceResidentPacked (store base write clear)
open Sys.KService (Response)
open Sys.KResident (Entry)
/-- Both shortcuts already carry a valid tag and zero value. Only an actual
paid return is classified. There is no setup transition after classification. -/
theorem guard {r : Response} {x : XSt} {i : Nat} (text : Text x.m.mem) (h : pair x r) :
    ∃ y : XSt, Trail i (delay r) (entry r x) ⟨0x11e80a,y⟩ ∧
      y.m.mem = x.m.mem ∧ y.r 5 = x.r 5 ∧ encoded y r := by
  cases r with
  | rejected | cancelled => exact ⟨x,rfl,rfl,rfl,h⟩
  | invalid =>
    obtain ⟨ax,dx,zero⟩ := h
    obtain ⟨u,p,mem,reg⟩ := tests (i := i) text
    rw [ite_eq_left ax,ite_eq_left dx] at p
    obtain ⟨y,q,m,o,v⟩ := invalid (x := u) (i := i) (mem.symm ▸ text)
      ((reg 8 (by decide)).trans zero)
    exact ⟨y,p.join q,m.trans mem,o.trans (reg 5 (by decide)),v⟩
  | result v =>
    obtain ⟨ax,dx⟩ := h
    obtain ⟨u,p,mem,reg⟩ := tests (i := i) text
    rw [ite_eq_right (show x.r 0 ≠ 0 by omega),ite_eq_left ax] at p
    obtain ⟨w,q,m,g⟩ := threshold (x := u) (i := i) (mem.symm ▸ text)
    have small := (reg 2 (by decide)).trans dx
    rw [ite_eq_left (show u.r 2 < 256 by rw [small]; exact v.toNat_lt_size)] at q
    obtain ⟨y,a,c,o,b⟩ := result (i := i) (x := w) (v := v) ((m.trans mem).symm ▸ text)
      ((g 2).trans small)
    exact ⟨y,(p.join q).join a,c.trans (m.trans mem),o.trans ((g 5).trans (reg 5 (by decide))),b⟩

#print axioms guard

end FormLang.Architecture.ServiceResidentWitnessElf.Answer
