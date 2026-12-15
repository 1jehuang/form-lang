import FormLang.Architecture.ServiceResidentRawBatch

namespace FormLang.Architecture.ServiceResident.Raw
open Sys.KResident ServiceResidentWitnessElf

private theorem rejectFields (ps : List (Nat × Bytes)) (lane len : Nat) (rest : List Nat)
    (tail : Bytes) (sizes : ∀ p ∈ ps, p.2.length ≤ 268) (large : 268 < len) (width : len < 2^16) :
    readFields readPacket (ps.map Prod.fst ++ lane :: rest)
      (ps.flatMap (fun p => putPacket p.2) ++ (putLE 2 len ++ tail)) = none := by
  induction ps with
  | nil =>
    have bad : 268 < Sys.KServiceFraming.size (UInt8.ofNat len) (UInt8.ofNat (len / 256)) := by
      simp only [Sys.KServiceFraming.size, UInt8.toNat_ofNat']
      omega
    have fail : readPacket (putLE 2 len ++ tail) = none := by
      change readPacket (UInt8.ofNat len :: UInt8.ofNat (len / 256) :: tail) = none
      rw [readPacket, Sys.KServiceFraming.oversized _ _ _ bad]
    simp [readFields, fail]
  | cons p ps ih =>
    have ok (bs : Bytes) : readPacket (putPacket p.2 ++ bs) = some (p.2, bs) := by
      have bound := sizes p (by simp)
      rw [readPacket, show putPacket p.2 = Sys.KServiceFraming.frame p.2 bound by rfl,
        Sys.KServiceFraming.roundtrip _ _ bound]
    simp [readFields, ok, ih (fun q hq => sizes q (List.mem_cons_of_mem _ hq))]

theorem Oversize.none {h m ps lane len} (bad : Oversize h m ps lane len) (s : State)
    (tail : Bytes) : readBatch h s (body m ps len ++ tail) = none := by
  obtain ⟨rest, rows⟩ := bad.rows
  simp [body, Batch.bytes, readBatch, getLE_putLE 2 m _ bad.fits, bad.nz, bad.subset,
    rows, rejectFields ps lane len rest tail bad.sizes bad.large bad.width]

theorem outside {h : Header} {m : Nat} (fit : m < 2^16) (off : m &&& h.enabled ≠ m)
    (s : State) (tail : Bytes) : readBatch h s (putLE 2 m ++ tail) = none := by
  simp [readBatch, getLE_putLE 2 m tail fit, off]

#print axioms Oversize.none
#print axioms outside

end FormLang.Architecture.ServiceResident.Raw
