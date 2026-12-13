import FormLang.Sys.TsoRepair
import FormLang.Sys.Wp
open FormLang Sys Tso SC Repair Backend.X64

def hazard : Sys Unit := do
  store (arg 0) (arg 2)
  let _ ← load (arg 1)

def safeAlias : Sys Unit := do
  store (arg 0) (arg 2)
  let _ ← load (arg 0)

def clobber : Sys Unit := do
  store (arg 0) (arg 2)
  setImm (arg 0) 1
  let _ ← load (arg 0)

def st : List UInt8 := [0x4d,0x8d,0x34,0xff,0x49,0x89,0x16]
def ld : List UInt8 := [0x4d,0x8d,0x34,0xf7,0x49,0x8b,0x06]
def mf : List UInt8 := [0x0f,0xae,0xf0]
def fixed : List Isa.Basic := [.st 0 2,.fence,.ld 16 1]

def twice : Sys Unit := Wp.swap *> Wp.swap
example : checkSys twice = false := rfl
example : repair twice = some [.ld 16 0,.ld 17 1,.st 0 17,.st 1 16,.fence,
    .ld 18 0,.ld 19 1,.st 0 19,.st 1 18] := rfl

example : build hazard = some (fixed, st ++ mf ++ ld) := rfl
example : body (gen hazard) = some (st ++ ld) := rfl
example : checkSys hazard = false := rfl
example : build safeAlias = some ([.st 0 2,.ld 16 0], st ++ [77,141,52,255,73,139,6]) := rfl
example : repair clobber = some [.st 0 2,.li 0 1,.fence,.ld 16 0] := rfl
example : (build sbSys).map Prod.snd = body (gen sbSys) := rfl
example : (build sbSys).isSome := by decide +kernel
example : repair (hazard *> hazard) = some (fixed ++ [.st 0 2,.fence,.ld 17 1]) := rfl

example : TsoCheck.admit (fixed.map TOp.basic) (st ++ mf ++ ld) ∧
    !TsoCheck.admit (fixed.map TOp.basic) (st ++ ld) ∧
    !TsoCheck.admit (fixed.map TOp.basic) (st ++ ld ++ mf) ∧
    !TsoCheck.admit (fixed.map TOp.basic) (st ++ [15,174,232] ++ ld) ∧
    !TsoCheck.admit [.basic (.st 0 2),.basic (.ld 16 1)] (st ++ ld) := by decide +kernel

example : build (ifZero (arg 0) hazard safeAlias) = none := rfl
example : build (whileNz (arg 0) hazard) = none := rfl
example : build (asm [.basic .fence]) = none := rfl
example : build (hazard *> Sys.emit (.basic (.ldw .b1 0 1))) = none := rfl
example : build (Sys.emit (.basic (.stw .b4 0 1))) = none := rfl
example : build (store (arg 7) (arg 0)) = none := rfl
example : build (imm (2^64)) = none := rfl

#print axioms FormLang.Sys.Tso.SC.Repair.insert_domain
#print axioms FormLang.Sys.Tso.SC.Repair.checkSys_sc
#print axioms FormLang.Sys.Tso.SC.Repair.insert_spec
#print axioms FormLang.Sys.Tso.SC.Repair.insert_minimal
#print axioms FormLang.Sys.Tso.SC.Repair.projection
#print axioms FormLang.Sys.Tso.SC.Repair.repair_spec
#print axioms FormLang.Sys.Tso.SC.Repair.repair_run
#print axioms FormLang.Sys.Tso.SC.Repair.body_eq
#print axioms FormLang.Sys.Tso.SC.Repair.build_spec
#print axioms FormLang.Sys.Tso.SC.Repair.build_minimal
#print axioms FormLang.Sys.Tso.SC.Repair.build_sc

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected output directory")
  for (name, m) in [("hazard",hazard),("alias",safeAlias),("clobber",clobber),
                    ("explicit",sbSys),("twice",twice)] do
    let some (q,bytes) := build m | throw (IO.userError s!"build failed: {name}")
    unless TsoCheck.admit (q.map TOp.basic) bytes do throw (IO.userError s!"rejected: {name}")
    IO.FS.writeBinFile (dir ++ "/" ++ name) ⟨bytes.toArray⟩
