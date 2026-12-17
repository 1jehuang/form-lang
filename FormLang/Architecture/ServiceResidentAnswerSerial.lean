import FormLang.Architecture.ServiceResidentAnswerComposition

namespace FormLang.Architecture.ServiceResidentWitnessElf.Answer
open Backend.X64
open Dispatch.Low (touch)
open Gate (S)
open Packet (Code)
open Scrub.Low (byte)
open ServiceResidentPacked (store base write clear)
open Sys.KService (Response)
open Sys.KResident (Entry)

theorem full {b : XSt} {i} : partialRAM b i 680 = (clear b i).m.mem := by
  rfl

private theorem projected {u x : XSt} (eq : u.m.mem = x.m.mem) :
    (bump u 0x11b400).m.mem = (Publish.advance x).m.mem := by
  exact congrArg (fun m : Nat → Nat => X86.upd m 0x11b400 ((m 0x11b400 + 1) % 2^64)) eq

private theorem live {i : Nat} {u : XSt} (text : Text u.m.mem) :
    Trail i 1 ⟨0x11e840,u⟩ ⟨0x11e848,bump u 0x11b400⟩ := by
  have h := fire (i := i) (x := u) (at_11e840 text) (by decide) rfl
  have e (p : Nat) : act .serial 8 ⟨p,u⟩ = ⟨p+8,bump u (p+8-0x3448)⟩ := rfl
  rw [e, show 0x11e840 + 8 = (0x11e848 : Nat) by decide,
    show 0x11e848 - 0x3448 = (0x11b400 : Nat) by decide] at h
  exact h

theorem serial {i : Nat} {b u : XSt} (text : Text u.m.mem)
    (eq : u.m.mem = (clear b i).m.mem) :
    ∃ v : XSt, Trail i 1 ⟨0x11e840,u⟩ ⟨0x11e848,v⟩ ∧
      v.m.mem = (Controller.publish b i).m.mem ∧ (∀ q, v.r q = u.r q) ∧
      v.m.mem 0x11b400 = (u.m.mem 0x11b400 + 1) % 2^64 := by
  refine ⟨bump u 0x11b400, live text, ?_, fun _ => rfl, rfl⟩
  unfold Controller.publish
  exact projected (u := u) (x := clear b i) eq

#print axioms full
#print axioms serial
end FormLang.Architecture.ServiceResidentWitnessElf.Answer
