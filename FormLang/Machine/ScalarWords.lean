import FormLang.Machine.RVCold

namespace FormLang.Machine.ScalarWords
open Isa Backend.Rv64 Stage2 Stage2.NativeBootstrap Stage2.NativeTrapRun

theorem fit {C xs} (ok : lowerA C = .ok xs) (sz : xs.length*4 ≤ 0xec000) :
    Wire.Fits (Isa.assemble C) := by
  obtain ⟨adm,len⟩ := admission (C := C) (k := 0) (rest := C) ok
  intro w hw
  obtain ⟨i,hi,hw⟩ := List.mem_flatMap.mp hw
  have a := adm i hi
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hi
  obtain ⟨b,_,_,hb,_⟩ := (lowerFrom_layout C C 0 xs ok).1 j hj
  generalize C[j] = ins at a hw hb
  cases ins with
  | basic op =>
    cases op <;> simp [NativePass.Admitted, NativeCompiler.Supported, Isa.encode] at a hw <;> omega
  | bz r d =>
    obtain ⟨hr,o,h,_⟩ := lowerI_bz hb
    obtain ⟨lo,up,_⟩ := tgt_ok h
    simp [Isa.encode,encInt] at hw
    split at hw <;> simp at hw <;> omega
  | jmp d =>
    obtain ⟨o,h,_⟩ := lowerI_jmp hb
    obtain ⟨lo,up,_⟩ := tgt_ok h
    simp [Isa.encode,encInt] at hw
    split at hw <;> simp at hw <;> omega

theorem accepted {C xs} (ok : lowerA C = .ok xs) (sz : xs.length*4 ≤ 0xec000) :
    Target.check ⟨Wire.encode C⟩ (compilerImage xs) .rv64 = some C := by
  have h := image_fits sz
  unfold Fits DIGITS at h
  rw [List.length_drop, Array.length_toList] at h
  have small : (compilerImage xs).size ≤ 0xf1000 := by
    rw [ByteArray.size]
    omega
  simp [Target.check, Wire.decode_encode (fit ok sz), Target.verify, RVScalar.accept, ok, sz, small]

end FormLang.Machine.ScalarWords
