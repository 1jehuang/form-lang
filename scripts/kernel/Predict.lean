import FormLang.Sys.KResidentStreamStep

/- Private streaming predictor. Each message is one *complete* header or
batch (without ACKs), preceded by a u16 byte count for pipe delimiting.
The VM driver checks each returned record before echoing its ticket.
This transport is not used by the guest or exposed on a tenant socket. -/
open FormLang.Sys.KResident

private def exact (n : Nat) : IO ByteArray := do
  let input ← IO.getStdin
  let mut bytes := ByteArray.empty
  while bytes.size < n do
    let part ← input.read (n - bytes.size).toUSize
    if part.isEmpty then throw (IO.userError "truncated predictor input")
    bytes := bytes ++ part
  return bytes

private def message (limit : Nat) : IO Bytes := do
  let len ← exact 2
  let n := len[0]!.toNat + 256 * len[1]!.toNat
  if n > limit then throw (IO.userError "oversized predictor input")
  return (← exact n).toList

private def emit (bs : Bytes) : IO Unit := do
  let output ← IO.getStdout
  output.write bs.toByteArray
  output.flush

def main : IO UInt32 := do
  let some h := Stream.header? (← message Stream.headerLimit) | return 1
  emit h.ready
  let mut s := h.start
  repeat
    match Stream.step? h s (← message Stream.batchLimit) with
    | none => return 1
    | some .stop =>
      emit (done s.count)
      return 0
    | some (.turn t) =>
      emit (t.bytes h.nonce)
      s := t.after
  return 1
