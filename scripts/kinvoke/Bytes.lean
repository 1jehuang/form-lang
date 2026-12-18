import scripts.serverless.emit
import FormLang.Backend.X64Invoke

open FormLang.Backend.X64 FormLang.Backend.X64.Invoke

set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

-- Import the actual reference emitter rather than copying its `do` block into the test.
theorem producer : invokeObject = Invoke.object := by rfl

theorem productionBytes : invokeObject = .ok (elfObj "form_invoke" ⟨expected.toArray⟩) := by
  exact producer.trans exactObject

-- Same one-byte changes as the linked-image controls. Both result mutants
-- still decode as legal instructions but select the wrong register.
theorem mutants :
    dec (bytesOf (expected.set 0 0x52)) = some (.push 2, 1) ∧
    dec (bytesOf ((expected.set 69 0x19).drop 67)) = some (.jz 281, 6) ∧
    dec (bytesOf ((expected.set 355 0xc8).drop 353)) = some (.movR 0 9, 3) ∧
    dec (bytesOf ((expected.set 358 0xc2).drop 356)) = some (.movR 2 8, 3) ∧
    dec (bytesOf ((expected.set 360 0x5e).drop 359)) = some (.pop 14, 2) ∧
    dec (bytesOf ((expected.set 369 0x90).drop 369)) = none := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

#print axioms productionBytes
#print axioms mutants
#print axioms decoded
#print axioms Invoke.arguments
#print axioms Invoke.sysv

#eval show IO Unit from do
  let some path ← IO.getEnv "KINVOKE_BYTES" | throw (IO.userError "use scripts/kinvoke/check.sh")
  IO.FS.writeBinFile path ⟨expected.toArray⟩
  let offsets := (List.range program.length).map (fun k => toString (bpos program k))
  IO.FS.writeFile (path ++ ".offsets") (String.intercalate " " offsets)
