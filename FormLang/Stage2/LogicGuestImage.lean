import FormLang.Stage2.LogicGuest
import FormLang.Stage2.NativeReboot

/-! Re-read the payload of the emitted ELF and run the decoded instructions.
This uses the existing backend's payload entry and memory relation, not a
claim about the hardware, boot monitor or the host path to the file. -/
namespace FormLang.Stage2.LogicGuest
open Isa SelfHost AffineGuest LogicCheck Backend.Rv64 NativeBootstrap

private theorem payload_end : start (compile program) (compile program).length = 436 := by
  rw [start_len]
  decide +kernel

/-- Exact payload length including the terminal ECALL, not a bound on the
number of dynamic steps. -/
theorem emitted_size {P} (ok : lowerA (compile program) = .ok P) : P.length = 437 := by
  obtain ⟨pre,rfl,size⟩ := (lowerFrom_layout _ _ 0 _ ok).2
  rw [List.length_append,size,← start_len,payload_end]
  rfl

/-- The real image emitter succeeds and its payload, decoded from bytes,
computes exactly the packed verdict. The image is fixed before choosing
an input or initial register and memory contents. -/
theorem run_elf :
    ∃ img P, Front.parse text = some program ∧ image (compile program) = .ok img ∧
      decodePayload (elf img).data.toList = some P ∧ P.length = 437 ∧ fetchR P 436 = some .ecall ∧
      ∀ {w : Frame} {s : MSt} {gp x}, Framed w → At s.mem base w → Rel gp window s x →
        ∃ y n, RSteps P 0 x 436 y n ∧ y.mem (gp + 8 * 524287) = (check w).toNat := by
  obtain ⟨P,ok,words⟩ := emitted
  have len := emitted_size ok
  have packed := NativeElf.image_eq _ _ words (by rw [List.length_map, len]; decide)
  have decoded := decode_image ok (by rw [len]; decide)
  have halt := fetch_map_ecall (sim_halt ok)
  rw [payload_end] at halt
  refine ⟨_,_,source_parse,packed,decoded,by rw [List.length_map,len],halt,?_⟩
  intro w s gp x framed input rel
  obtain ⟨_,e,_,bit⟩ := run_frame framed input
  obtain ⟨_,_,steps,related,_⟩ := e.rv64 ok rel
  rw [payload_end] at steps
  exact ⟨_,_,decoded_steps steps,(related.mem 524287 (by decide)).trans bit⟩

end FormLang.Stage2.LogicGuest
