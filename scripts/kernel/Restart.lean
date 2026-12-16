import FormLang.Architecture.ServiceResidentRestartWire

/-! Two live private predictor transcripts, captured before STOP. The test
supervisor supplies the principal-to-slot mapping and frozen clock. -/
open FormLang.Sys.KResident
open FormLang.Architecture.ServiceResident.Grant.Restart

private def require (label : String) (ok : Bool) : IO Unit := do
  unless ok do throw (IO.userError label)

private def check (x y : Bytes) : IO Unit := do
  let some a := visit? 0 1 x | throw (IO.userError "A: first boot")
  let some b := visit? 1 1 x | throw (IO.userError "B: first boot")
  let some a' := visit? 1 1 y | throw (IO.userError "A: second boot")
  let some b' := visit? 0 1 y | throw (IO.userError "B: second boot")
  let seed : Rate.Snapshot := ⟨⟨0,8⟩,none⟩
  let snap := fun epoch fuel tokens =>
    (⟨⟨epoch,fuel⟩,some ⟨123,tokens * Rate.period⟩⟩ : Rate.Snapshot)
  let first := snap 1 7 7
  let last := snap 2 5 6
  require "first approved balances" ((a.run seed).any (same first) &&
    (b.run seed).any (same (snap 1 8 7)))
  require "reordered A and B" ((replay 42 seed [.boot a,.boot a']).any (same last) &&
    (replay 93 seed [.boot b,.boot b']).any (same (snap 2 7 6)))
  require "slot or epoch reuse" ((replay 42 seed [.boot a,.boot b']).isNone &&
    (replay 42 seed [.boot a,.boot a]).isNone && (({a' with slot := 2} : Visit).run first).isNone)
  require "bucket continuity" ((a'.run {first with bucket := none}).isNone &&
    (a'.run (snap 1 7 8)).isNone &&
    (a'.run {first with bucket := some ⟨122,7 * Rate.period⟩}).isNone)
  require "exact framing" ((visit? 0 1 (x ++ [0])).isNone &&
    (visit? 0 1 y.dropLast).isNone && (visit? 0 0 x).isNone && (visit? 0 2 y).isNone)
  let [t] := a'.turns | throw (IO.userError "expected one exchange")
  let changed := {a' with turns := [{t with retained := t.retained ++ [0]}]}
  require "retained batch mutation" ((changed.run first).isNone)
  -- The lost publication case is a separate synthetic cut, not another
  -- physical observation. A durable but unpublished debit is still spent.
  let packet := FormLang.Sys.KService.Wire.encode ⟨0,0,41,[1],false⟩
  let cut := fun settled db => Part.gap ⟨packet,123,settled,db⟩
  require "unpublished reservation" ((replay 42 seed [cut false first,.boot a']).any (same last) &&
    (replay 42 seed [cut false seed,.boot a]).any (same first) &&
    (replay 42 seed [cut true seed]).isNone &&
    (replay 42 seed [cut false (snap 1 6 7)]).isNone &&
    (replay 42 seed [cut false (snap 1 7 8)]).isNone)
  IO.println "PASS: reordered restart, exact balances, replay, slot, bucket, framing and loss controls"

#print axioms check

def main (args : List String) : IO Unit := do
  let [left,right] := args | throw (IO.userError "expected two predictor captures")
  check (← IO.FS.readBinFile left).data.toList (← IO.FS.readBinFile right).data.toList
