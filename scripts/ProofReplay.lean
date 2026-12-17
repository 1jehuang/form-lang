import FormLang.Stage2.ProofVectorReceipt
import Lean.Elab.Deriving.FromToJson

/-! Replay untrusted byte/word captures. This does not generate Lean source
or interpret a theorem, AST, label, verdict, or expression supplied by JSON.
Run with scripts/test-proof-replay.py after building the imports. -/
namespace ProofReplay
open FormLang.Stage2 ProofGate

deriving instance Lean.FromJson for Transcript

structure Capture where
  files : Files
  transcript : Transcript
  elf : Option (List Nat)
  deriving Lean.FromJson

-- Model complete regular-file observations for the captured bytes. These
-- are not claims about the descriptors used by the process at capture time.
private def observation (fs : Files) : ProofInbox.Observations := fun path => do
  let (_,raw) ← fs.find? (fun f => ProofInbox.sibling [] f.1 == path)
  let bytes := raw.map Nat.toUInt8
  return ⟨(1,1),(1,1),bytes.length,bytes,bytes.length,true⟩

def accept (c : Capture) : Bool := Id.run do
  let some (stem,_) := c.files.head? | return false
  let some files := ProofInbox.load (observation c.files) (ProofInbox.sibling [] stem) | return false
  if files != c.files then return false
  match c.elf with
  | some bs =>
    if !bs.all (· < 256) then return false
    let file := bs.map Nat.toUInt8
    return verify files c.transcript file || ProofVector.verify files c.transcript file
  | none => return c.transcript.count > 0 && replay true files ⟨[],[],[]⟩ c.transcript

-- Lake caches compiled modules. Refuse stale include_str values even for
-- changes which happen to leave the emitted instructions unchanged.
def checkSources (base : System.FilePath) (stage : LinuxSeed.Stage) : IO Unit := do
  let check (path : String) (text : String) : IO Unit := do
    unless (← IO.FS.readBinFile (base / path)) == text.toUTF8 do
      throw (IO.userError s!"stale seed source: {base / path}; rebuild LinuxSeedSource and its dependents")
  for s in stage.sources do check s.path s.text
  check "bootstrap/host.txt" LinuxSeed.hostText
  check "bootstrap/registers-seed.form" LinuxSeed.registerSeed

end ProofReplay

def main (args : List String) : IO UInt32 := do
  let corePath :: args := args | throw (IO.userError "expected cold compiler and JSON captures")
  if args.isEmpty then throw (IO.userError "expected JSON capture files")
  -- The core has the resolved command proofs. The installed host has its
  -- own mandatory, independent whole-file receipt against all live inputs.
  let some mount := (System.FilePath.mk corePath).parent | throw (IO.userError "missing core mount")
  ProofReplay.checkSources mount .core
  ProofReplay.checkSources "." .live
  let core := (← IO.FS.readBinFile corePath).data.toList
  let host := (← IO.FS.readBinFile "form").data.toList
  unless FormLang.Stage2.LinuxSeed.verify core do
    throw (IO.userError "cold compiler differs from its reconstructed sources")
  unless FormLang.Stage2.LinuxSeed.Live.verify host do
    throw (IO.userError "installed host differs from the reconstructed checkout")
  if FormLang.Stage2.LinuxSeed.verify (0 :: core.tail) ||
      FormLang.Stage2.LinuxSeed.Live.verify (0 :: host.tail) then
    throw (IO.userError "altered compiler passed")
  for arg in args do
    let json ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile arg))
    let c ← IO.ofExcept (Lean.fromJson? (α := ProofReplay.Capture) json)
    IO.println (if ProofReplay.accept c then "ok" else "reject")
  return 0
