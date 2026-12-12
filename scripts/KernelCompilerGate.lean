import Lean
import FormLang.Architecture.KernelCompiler
open FormLang Isa Sys KCapstone2 Stage2 SelfHost Architecture.KernelCompiler

private def handler := kcall2 1024 128 16
private def source := toText handler ++ "\n"
private def bytes : ByteArray := ⟨((assemble (compile handler)).flatMap fun n =>
  (List.range 8).map fun k => UInt8.ofNat (n / 256^k)).toArray⟩

private def require (ok : Bool) (msg : String) : IO Unit :=
  unless ok do throw (IO.userError msg)

private def selftest : IO Unit := do
  require (acceptBytes 1024 128 16 bytes) "valid handler rejected"
  require (!(acceptBytes 1024 128 16 (bytes.extract 0 (bytes.size-1)))) "truncated byte accepted"
  require (!(acceptBytes 1024 128 16 (bytes ++ ⟨#[0]⟩))) "trailing partial word accepted"
  require (!(acceptBytes 1024 128 16 (bytes ++ ⟨#[0,0,0,0,0,0,0,0]⟩))) "trailing word accepted"
  require (!(acceptBytes 2048 128 16 bytes)) "wrong handler parameters accepted"
  for i in [0, 7, 8, bytes.size/2, bytes.size-1] do
    let mutant := bytes.set! i (bytes[i]! ^^^ 1)
    require (!(acceptBytes 1024 128 16 mutant)) s!"mutation accepted at {i}"
  IO.println s!"PASS: {bytes.size} handler bytes and 9 negative artifact controls"

def main (args : List String) : IO Unit := do
  match args with
  | ["source", path] =>
    require ((Front.parseString source).map ser == some (ser handler)) "source roundtrip failed"
    IO.FS.writeFile path source
  | ["check", path] =>
    let b ← IO.FS.readBinFile path
    if h : acceptBytes 1024 128 16 b = true then
      let artifact := ofBytes 1024 128 16 b h
      require (artifact.image OUT == (decoded b).head!) "certificate not bound to input bytes"
      IO.println s!"PASS: certified handler fetched from {b.size} supplied bytes"
    else throw (IO.userError "handler image rejected")
  | ["test"] => selftest
  | _ => throw (IO.userError "usage: source PATH | check PATH | test")

#print axioms FormLang.Architecture.KernelCompiler.source_to_isolation
#print axioms FormLang.Architecture.KernelCompiler.isolation
#print axioms FormLang.Architecture.KernelCompiler.sameBytes
