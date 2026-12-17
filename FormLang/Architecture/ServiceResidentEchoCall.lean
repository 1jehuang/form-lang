import FormLang.Architecture.ServiceResidentEchoCursor

namespace FormLang.Architecture.ServiceResidentWitnessElf.Echo
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)

theorem enter (w : Field) {c : Core} {st d : Status} {i r : Nat}
    (h : Ready c) (args : Args w c) :
    At st d w.setup c w.start i r (w.beginRead c) w.reader.beginPC i r := by
  obtain ⟨base, sp, bp, si, di, port, mask, sent⟩ := c
  obtain ⟨t, hs, _, _⟩ := h
  change sp = 0x11af90 at hs
  subst sp
  cases w with
  | nonce =>
    intro ax cx dx z
    refine ⟨ax, cx, dx, z, ?_⟩
    refine logStep (at_11ea31 t) rfl (by decide) rfl trivial ?_
    refine logStep (at_11ea36 t) rfl (by decide) rfl trivial ?_
    rfl
  | number =>
    have hd : di = 0x11afd8 := args rfl
    subst di
    intro ax cx dx z
    refine ⟨ax, cx, 0, false, ?_⟩
    refine logStep (at_11eaa6 t) rfl (by decide) rfl trivial ?_
    refine logStep (at_11eaa8 t) rfl (by decide) rfl trivial ?_
    refine logStep (at_11eaad t) rfl (by decide) rfl (by simp only [Permit, pushAddr, act, point]) ?_
    simp only [act, point, pushAddr, show (0x11af90+2^64-8)%2^64 = 0x11af88 by decide]
    have called := t.word (by show 0x11af88 < 0x11e000; decide) 0x11eab2
    refine logStep (at_11e0c0 called) rfl (by decide) rfl trivial ?_
    simp only [act, show (0x11af88+2^64-40)%2^64 = 0x11af60 by decide]
    refine logStep (at_11e0c4 called) rfl (by decide) rfl (by simp only [Permit, stack]) ?_
    simp only [act, stack, show (0x11af60+24)%2^64 = 0x11af78 by decide]
    have saved := called.word (by show 0x11af78 < 0x11e000; decide) port
    refine logStep (at_11e0c9 saved) rfl (by decide) rfl trivial ?_
    refine logStep (at_11e0cd saved) rfl (by decide) rfl trivial ?_
    refine logStep (at_11e0d0 saved) rfl (by decide) rfl trivial ?_
    simp only [act, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    refine logStep (at_11e0d2 saved) rfl (by decide) rfl (by simp only [Permit, stack]) ?_
    simp only [act, stack, show (0x11af60+16)%2^64 = 0x11af70 by decide]
    have frame := saved.word (by show 0x11af70 < 0x11e000; decide) bp
    refine logStep (at_11e0d7 frame) rfl (by decide) rfl trivial ?_
    refine logStep (at_11e0d9 frame) rfl (by decide) rfl trivial ?_
    rfl
  | owner =>
    intro ax cx dx z
    refine ⟨ax, cx, 0, false, ?_⟩
    refine logStep (at_11eacc t) rfl (by decide) rfl trivial ?_
    refine logStep (at_11eace t) rfl (by decide) rfl trivial ?_
    refine logStep (at_11ead3 t) rfl (by decide) rfl trivial ?_
    refine logStep (at_11ead8 t) rfl (by decide) rfl (by simp only [Permit, pushAddr, act, point]) ?_
    simp only [act, point, pushAddr, show (0x11af90+2^64-8)%2^64 = 0x11af88 by decide]
    have called := t.word (by show 0x11af88 < 0x11e000; decide) 0x11eadd
    refine logStep (at_11e0c0 called) rfl (by decide) rfl trivial ?_
    simp only [act, show (0x11af88+2^64-40)%2^64 = 0x11af60 by decide]
    refine logStep (at_11e0c4 called) rfl (by decide) rfl (by simp only [Permit, stack]) ?_
    simp only [act, stack, show (0x11af60+24)%2^64 = 0x11af78 by decide]
    have saved := called.word (by show 0x11af78 < 0x11e000; decide) port
    refine logStep (at_11e0c9 saved) rfl (by decide) rfl trivial ?_
    refine logStep (at_11e0cd saved) rfl (by decide) rfl trivial ?_
    refine logStep (at_11e0d0 saved) rfl (by decide) rfl trivial ?_
    simp only [act, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    refine logStep (at_11e0d2 saved) rfl (by decide) rfl (by simp only [Permit, stack]) ?_
    simp only [act, stack, show (0x11af60+16)%2^64 = 0x11af70 by decide]
    have frame := saved.word (by show 0x11af70 < 0x11e000; decide) bp
    refine logStep (at_11e0d7 frame) rfl (by decide) rfl trivial ?_
    refine logStep (at_11e0d9 frame) rfl (by decide) rfl trivial ?_
    rfl

#print axioms enter

end FormLang.Architecture.ServiceResidentWitnessElf.Echo
