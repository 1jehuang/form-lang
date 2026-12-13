import FormLang.Architecture.ServiceCapstone
import FormLang.Backend.X64ServiceWire
import FormLang.Backend.X64GuestCall
import FormLang.Architecture.PairedImage
open FormLang.Sys.KBootPages

private instance (b : ByteArray) (r : Nat) (k : Access) (v p : Nat) :
    Decidable (Walk b r k v p) := by
  unfold Walk permit
  infer_instance

-- Non-vacuity probes for the walk, in addition to the universal proof.
private def probes (b : ByteArray) (t : Tenant) : Bool :=
  let walk := Walk b (jobCR3 b t / 4096)
  let data := (root t + 4)*4096
  let va := 0x200000 + slot t * 4096
  decide (walk .fetch 0x200000 0x200000) &&
  decide (walk .read va data) && decide (walk .write va data) &&
  decide (walk .write 0x204fff (data + 8191))

-- Internal endpoint. check.py authenticates the envelope and sends that same snapshot.
def main (args : List String) : IO UInt32 := do
  let stdin ← IO.getStdin
  let mut b := ByteArray.empty
  repeat
    let chunk ← stdin.read 65536
    if chunk.isEmpty then break
    b := b ++ chunk
  if !accept b then
    IO.eprintln "FAIL: Lean rejected page tables or job CR3"
    return 1
  if !FormLang.Architecture.PairedImage.accept b then
    IO.eprintln "FAIL: paired dispatcher initialization or executable bytes"
    return 1
  if !FormLang.Backend.X64.Placement.layout b .a || !FormLang.Backend.X64.Placement.layout b .b then
    IO.eprintln "FAIL: invalid private job addresses or saved stack"
    return 1
  if !FormLang.Backend.X64.Guest.Shim.check b || !FormLang.Backend.X64.Guest.Exit.check b then
    IO.eprintln "FAIL: invalid user shim, output stores or exit interrupt"
    return 1
  if !probes b .a || !probes b .b then
    IO.eprintln "FAIL: walk probes"
    return 1
  if !FormLang.Backend.X64.Receipt.accept b then
    IO.eprintln "FAIL: invalid paired reporting slice"
    return 1
  if args == ["--service-wire"] then
    let some bytes := FormLang.Architecture.ServiceCapstone.check b | return 1
    (← IO.getStdout).write ⟨bytes.toArray⟩
    return 0
  if args == ["--wire"] then
    let some bytes := FormLang.Backend.X64.ServiceWire.oracle b | return 1
    (← IO.getStdout).write ⟨bytes.toArray⟩
    return 0
  if args == ["--predict"] then
    for t in [Tenant.a, Tenant.b] do
      match FormLang.Backend.X64.PairedService.predict b t with
      | some (.result byte) => IO.println s!"{byte.toNat}"
      | some .invalid => IO.println "invalid"
      | _ => return 1
    return 0
  IO.println "PASS: both job CR3s and 4096 paging entries, tokens and nine linked functions"
  return 0
