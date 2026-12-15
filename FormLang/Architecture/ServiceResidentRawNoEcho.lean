import FormLang.Architecture.ServiceResidentRawWire

namespace FormLang.Architecture.ServiceResident.Raw
open Sys.KResident ServiceResidentWitnessElf

/-- No suffix repairs the projected reads of a rejected complete echo. -/
theorem noEcho {h s b wire pre e post bad} (ok : Batch.Valid h s b)
    (w : Abort.Wire h s b wire pre e post bad) (len : 17 ≤ bad.length) (tail : Bytes) :
    readTurn h s (Traffic.stream false (Abort.ops h s b wire) ++ tail) = none := by
  let rx := pre.flatMap (Entry.ack h.nonce) ++ (Traffic.attempted h.nonce e bad ++ tail)
  have parsed : readBatch h s (b.bytes ++ rx) = some (b, rx) := readBatch_iff.mpr ⟨ok, rfl⟩
  rw [w.rx, List.append_assoc, List.append_assoc, readTurn, parsed]
  change ((consume ((play s b).acks h.nonce) rx).bind fun rest => some (play s b, rest)) = none
  cases c : consume ((play s b).acks h.nonce) rx with
  | none => rfl
  | some rest =>
    have eq := consume_iff.mp c
    rw [Turn.acks, w.entries, List.flatMap_append, List.flatMap_cons,
      List.append_assoc, List.append_assoc] at eq
    exact False.elim ((attempted w.miss len).2.2.1 tail _ (List.append_cancel_left eq))

#print axioms noEcho
end FormLang.Architecture.ServiceResident.Raw
