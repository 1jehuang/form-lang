import FormLang.Architecture.ServiceResidentRawRun

namespace FormLang.Architecture.ServiceResident.Raw
open Sys.KResident ServiceResidentWitnessElf

private theorem nonzeroPrefix {m : Nat} (fit : m < 2^16) (nz : m ≠ 0) (tail : Bytes) :
    putLE 2 m ++ tail ≠ [0,0] := by
  intro eq
  have read := getLE_putLE 2 m tail fit
  rw [eq] at read
  change some (0, ([] : Bytes)) = some (m, tail) at read
  exact nz (congrArg Prod.fst (Option.some.inj read)).symm

/-- A completed rejection's projected RX bytes cannot form the stop word. -/
theorem Reason.nonzero {ram x f h es s y k status i j xs ops}
    (r : Reason ram x f h es s y k status i j xs ops true) (rest : Bytes) :
    Traffic.stream false ops ++ rest ≠ [0,0] := by
  cases r with
  | mask fit off _ =>
    rw [mask_rx]
    apply nonzeroPrefix fit _ rest
    intro zero
    exact off ((subset fit).mpr (by simp [zero]))
  | size bad _ =>
    simp only [wide_rx, body, Batch.bytes, List.append_assoc]
    exact nonzeroPrefix bad.fits bad.nz _
  | echo ok a _ =>
    simp only [a.trace.rx, Batch.bytes, List.append_assoc]
    exact nonzeroPrefix ok.maskFits ok.nonempty _

#print axioms Reason.nonzero
end FormLang.Architecture.ServiceResident.Raw
