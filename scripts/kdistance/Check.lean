import FormLang.Backend.X64DistanceResume
import Lean

open FormLang.Sys KDistance FormLang.Backend.X64.Guest

open Lean in
run_meta do
  let targets := #[``mismatches, ``cost, ``no_wrap, ``exact_distance,
                   ``charged, ``returned, ``isolated, ``DistanceResume.result,
                   ``DistanceResume.isolated, ``DistanceResume.remaining]
  for target in targets do
    for ax in ← collectAxioms target do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError m!"{target} depends on {ax}"
  logInfo m!"{targets.size} distance proof audits passed"

-- Exercise the generated request through the guest interpreter, not a host popcount.
private def vector (xs ys code : List UInt8) (expected : Nat) : IO Unit := do
  let some j := check xs ys | throw (IO.userError "unexpected rejection")
  let q := request 7 11 j
  unless q.input == 0 && q.code == code && distance j == expected &&
      (KInvoke.engine q.input q.code).map UInt8.toNat == some expected do
    throw (IO.userError s!"failed vector {xs} vs {ys}: {repr q}")

#eval show IO Unit from do
  vector [] [] [] 0
  vector [0xff] [0xff] (List.replicate 8 0) 0
  vector [0x01, 0x00] [0x00, 0x80] [1,0,0,0,0,0,0,0, 0,0,0,0,0,0,0,1] 2
  vector [0xab, 0x55] [0xa0, 0xff] [1,1,0,1,0,0,0,0, 0,1,0,1,0,1,0,1] 7
  vector (List.replicate 31 0x55) (List.replicate 31 0xaa) (List.replicate 248 1) 248
  let over := List.replicate 32 0
  unless (check [] [0]).isNone && (check [0] []).isNone && (check over over).isNone do
    throw (IO.userError "invalid length accepted")
  IO.println "5 guest vectors and 3 rejection vectors passed"
