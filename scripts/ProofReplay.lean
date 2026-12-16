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

end ProofReplay

def main (args : List String) : IO UInt32 := do
  if args.isEmpty then throw (IO.userError "expected JSON capture files")
  -- The seed conjunct of ProofGate.checks is common to every receipt.
  let seed := (← IO.FS.readBinFile "form").data.toList
  unless FormLang.Stage2.LinuxSeed.verify seed do
    throw (IO.userError "Linux seed differs from the reconstructed checkout")
  if FormLang.Stage2.LinuxSeed.verify (0 :: seed.tail) then
    throw (IO.userError "altered Linux seed passed")
  for arg in args do
    let json ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile arg))
    let c ← IO.ofExcept (Lean.fromJson? (α := ProofReplay.Capture) json)
    IO.println (if ProofReplay.accept c then "ok" else "reject")
  return 0
