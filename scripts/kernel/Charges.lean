import FormLang.Architecture.ServiceResidentChargeRead

/- Test only. Project issued records from RX, not evidence of TX delivery. -/
open FormLang.Sys.KResident FormLang.Architecture.ServiceResident.Charge

private def comparePairs : List String → IO Unit
  | [] => pure ()
  | input :: records :: rest => do
    let rx := (← IO.FS.readBinFile input).data.toList
    let some (h, _) := readHeader rx
      | throw <| IO.userError s!"invalid resident header: {input}"
    let expected ← IO.FS.readBinFile records
    unless (ledger rx).flatMap (Entry.bytes h.nonce) == expected.data.toList do
      throw <| IO.userError s!"projected record mismatch: {input}"
    comparePairs rest
  | _ => throw <| IO.userError "missing RECORDS file"

def main (args : List String) : IO Unit := do
  if args.isEmpty then throw <| IO.userError "usage: Charges.lean IN RECORDS [IN RECORDS ...]"
  comparePairs args
