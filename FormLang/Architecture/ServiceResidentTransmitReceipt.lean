import FormLang.Architecture.ServiceResidentTransmitLoad

namespace FormLang.Architecture.ServiceResidentWitnessElf.Transmit
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)

theorem emit_nonce {st : Status} {v : XSt} {c : Core} {i k : Nat}
    (r : Cursor .nonce v c k) (lt : k < Field.nonce.size) :
    At st Field.nonce.extra c Field.nonce.emit i (wrote .nonce c (symbol .nonce v k))
      (Field.nonce.afterByte k) i := by
  obtain ⟨inc, prev, permit, val, flag⟩ := r.load rfl lt r.pos.1
  change ((c.di+1)%2^64 == 0x11b410) = decide (k+1 = 8) at flag
  intro ax dx z
  refine ⟨(symbol .nonce v k).toNat, 0x3f8, decide (k+1 = 8), ?_⟩
  refine logStep (at_11e871 r.text) rfl (by decide) rfl trivial ?_
  refine logStep (at_11e875 r.text) rfl (by decide) rfl trivial ?_
  refine logStep (at_11e878 r.text) rfl (by decide) rfl permit ?_
  simp only [act, load, point, val]
  rw [prev]
  refine logStep (at_11e87c r.text) rfl (by decide) r.output trivial ?_
  refine logStep (at_11e87d r.text) rfl (by decide) rfl trivial ?_
  refine logStep (at_11e884 r.text) rfl (by decide) rfl trivial ?_
  simp only [Trail, act, wrote, r.data, Field.afterByte]
  simp only [flag, narrow, decide_eq_true_eq, Field.size]
  rw [inc]
  split <;> rename_i h <;> simp only [h, ↓reduceIte] <;> rfl

theorem emit_number {st : Status} {v : XSt} {c : Core} {i k : Nat}
    (r : Cursor .number v c k) (lt : k < Field.number.size) :
    At st Field.number.extra c Field.number.emit i (wrote .number c (symbol .number v k))
      (Field.number.afterByte k) i := by
  obtain ⟨inc, prev, permit, val, flag⟩ := r.load rfl lt r.pos.1
  change ((c.di+1)%2^64 == 0x11b408) = decide (k+1 = 8) at flag
  intro ax dx z
  refine ⟨(symbol .number v k).toNat, 0x3f8, decide (k+1 = 8), ?_⟩
  refine logStep (at_11e8b1 r.text) rfl (by decide) rfl trivial ?_
  refine logStep (at_11e8b5 r.text) rfl (by decide) rfl trivial ?_
  refine logStep (at_11e8b8 r.text) rfl (by decide) rfl permit ?_
  simp only [act, load, point, val]
  rw [prev]
  refine logStep (at_11e8bc r.text) rfl (by decide) r.output trivial ?_
  refine logStep (at_11e8bd r.text) rfl (by decide) rfl trivial ?_
  refine logStep (at_11e8c4 r.text) rfl (by decide) rfl trivial ?_
  simp only [Trail, act, wrote, r.data, Field.afterByte]
  simp only [flag, narrow, decide_eq_true_eq, Field.size]
  rw [inc]
  split <;> rename_i h <;> simp only [h, ↓reduceIte] <;> rfl

#print axioms emit_nonce
#print axioms emit_number

end FormLang.Architecture.ServiceResidentWitnessElf.Transmit
