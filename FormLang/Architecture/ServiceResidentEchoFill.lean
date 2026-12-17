import FormLang.Architecture.ServiceResidentEchoDefs
import FormLang.Architecture.ServiceResidentEchoPacked

namespace FormLang.Architecture.ServiceResidentWitnessElf.Echo
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)
open ServiceResidentPacked (write store)

private theorem fill_mem_eq (x y : XSt) (h : x.m.mem = y.m.mem) (p : Nat) (vs : List UInt8) :
    (fill x p vs).m.mem = (write y p vs).m.mem := by
  induction vs generalizing x y p with
  | nil => exact h
  | cons v vs ih =>
    rw [fill, write]
    apply ih
    simp only [put, touch, store, XSt.setM, h]

theorem fill_mem (x : XSt) (p : Nat) (vs : List UInt8) :
    (fill x p vs).m.mem = (ServiceResidentPacked.write x p vs).m.mem :=
  fill_mem_eq x x rfl p vs

theorem compare_fill (x : XSt) {p : Nat} (align : p%8 = 0) {vs : List UInt8}
    (len : vs.length = 8) (v : Nat) :
    ((fill x p vs).m.mem p % 2^64 = v%2^64 ↔ vs = Sys.KResident.putLE 8 v) := by
  rw [fill_mem]
  exact filled x align len v

theorem fill_frame (x : XSt) (p : Nat) (vs : List UInt8) (a : Nat)
    (far : a+8 ≤ p ∨ p+vs.length ≤ a) : (fill x p vs).m.mem a = x.m.mem a := by
  rw [fill_mem]
  apply ServiceResidentPacked.write_frame
  intro q lo hi
  unfold cell
  omega

#print axioms fill_mem
#print axioms compare_fill
#print axioms fill_frame

end FormLang.Architecture.ServiceResidentWitnessElf.Echo
