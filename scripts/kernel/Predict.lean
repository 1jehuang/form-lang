import FormLang.Sys.KResidentReview

/- Every input to this private checker carries its own u16 length prefix.
The header is followed by the initial account book. A proposed batch gets
provisional predictions, not permission to transmit. Its retained copy and
post-settlement rows are checked before the verdict and next iteration.
Only the original header, batch, ACKs and stop mask ever reach the guest. -/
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
  let hdr ← message Stream.headerLimit
  let initial ← message Review.limit
  let some (h, m) := Review.start? hdr initial | return 1
  emit h.ready
  let mut book := m
  let mut s := h.start
  repeat
    let data ← message Stream.batchLimit
    match Stream.step? h s data with
    | none => return 1
    | some .stop =>
      emit (done s.count)
      return 0
    | some (.turn t) =>
      emit (t.bytes h.nonce)
      let retained ← message Stream.batchLimit
      let rows ← message Review.limit
      let some (next, paid) := Review.confirm? h s book data retained rows | return 1
      emit [if paid then 1 else 0]
      book := next
      s := t.after
  return 1
