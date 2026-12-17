import FormLang.Architecture.ServiceResidentTransmitLoad

namespace FormLang.Architecture.ServiceResidentWitnessElf.Transmit
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)

private theorem touched {x : XSt} (a : Nat) (t : Text x.m.mem) :
    Text (touch x a).m.mem := by simp only [touch]; exact t

theorem emit_epoch {st : Status} {v : XSt} {c : Core} {i k : Nat}
    (r : Cursor .epoch v c k) (lt : k < Field.epoch.size) :
    At st Field.epoch.extra c Field.epoch.emit i
      (wrote .epoch c (symbol .epoch v k)) (Field.epoch.afterByte k) i := by
  obtain ⟨inc, prev, permit, val, flag⟩ := r.load rfl lt r.pos.1
  rw [← r.pos.2.1] at flag
  intro ax dx z
  refine ⟨(symbol .epoch v k).toNat, 0x3f8, decide (k+1 = Field.epoch.size), ?_⟩
  refine logStep (at_11e9bf r.text) rfl (by decide) rfl trivial ?_
  refine logStep (at_11e9c3 r.text) rfl (by decide) rfl trivial ?_
  refine logStep (at_11e9c6 r.text) rfl (by decide) rfl permit ?_
  have text := touched (x := c.base) (Enroll.prev ((c.si+1)%2^64)) r.text
  simp only [act, load, point, wrote]
  rw [val, prev]
  rw [prev] at text
  generalize touch c.base c.si = x at text ⊢
  refine logStep (at_11e9ca text) rfl (by decide) r.output trivial ?_
  refine logStep (at_11e9cb text) rfl (by decide) rfl trivial ?_
  refine logStep (at_11e9ce text) rfl (by decide) rfl trivial ?_
  simp only [Trail, act, Field.afterByte]
  simp only [flag, narrow, r.data, decide_eq_true_eq]
  rw [inc]
  split <;> rfl

#print axioms emit_epoch

theorem emit_fuel {st : Status} {v : XSt} {c : Core} {i k : Nat}
    (r : Cursor .fuel v c k) (lt : k < Field.fuel.size) :
    At st Field.fuel.extra c Field.fuel.emit i
      (wrote .fuel c (symbol .fuel v k)) (Field.fuel.afterByte k) i := by
  obtain ⟨inc, prev, permit, val, flag⟩ := r.load rfl lt r.pos.1
  rw [← r.pos.2] at flag
  intro ax dx z
  refine ⟨(symbol .fuel v k).toNat, 0x3f8, decide (k+1 = Field.fuel.size), ?_⟩
  refine logStep (at_11ea20 r.text) rfl (by decide) rfl trivial ?_
  refine logStep (at_11ea24 r.text) rfl (by decide) rfl trivial ?_
  refine logStep (at_11ea27 r.text) rfl (by decide) rfl permit ?_
  have text := touched (x := c.base) (Enroll.prev ((c.si+1)%2^64)) r.text
  simp only [act, load, point, wrote]
  rw [val, prev]
  rw [prev] at text
  generalize touch c.base c.si = x at text ⊢
  refine logStep (at_11ea2b text) rfl (by decide) r.output trivial ?_
  refine logStep (at_11ea2c text) rfl (by decide) rfl trivial ?_
  refine logStep (at_11ea2f text) rfl (by decide) rfl trivial ?_
  simp only [Trail, act, Field.afterByte]
  simp only [flag, narrow, r.data, decide_eq_true_eq]
  rw [inc]
  split <;> rfl

#print axioms emit_fuel

end FormLang.Architecture.ServiceResidentWitnessElf.Transmit
