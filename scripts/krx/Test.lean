import FormLang.Sys.KSerialRx
open FormLang.Sys FormLang.Sys.KSerialRx FormLang.Isa

def start (samples : List Nat) (byte : Nat) : MSt where
  regs := fun i => if i = 1 then samples.length else 999
  mem := fun i => if i = 0 then byte else samples.reverse[i-1]?.getD 888 &&& 0x9f

def check (samples : List Nat) (byte status reads : Nat) : Bool :=
  match exec 2000 rx (start samples byte) with
  | none => false
  | some (t,k) => t.regs 16 == status && t.regs 1 == 0 &&
    t.regs 20 == (if status == 1 then byte else 999) && k.get .load == reads && k.get .store == 0

#guard check [] 42 0 0
#guard check (List.replicate 100 0x60) 42 0 100
#guard check [0,32,64,1] 0 1 5
#guard check [0,0xff,1] 255 2 2
#guard check [1,0xff] 255 1 2
#guard (List.range 256).all fun b => check [0x61] b 1 2

def probe (v : Nat) : Bool :=
  let expected := if v / 128 != 0 || (v / 2) % 16 != 0 then 2 else v % 2
  check [v] 165 expected (if expected == 1 then 2 else 1) &&
  match drive 21 0 (start [v] 0) with
  | .rd .port 0x3fd .b8 k =>
    match k v with
    | .ret .timeout => expected == 0
    | .ret .lineError => expected == 2
    | .rd .port 0x3f8 .b8 j =>
      match j 165 with
      | .ret (.byte 165) => expected == 1
      | _ => false
    | _ => false
  | _ => false

#guard (List.range 256).all probe
#print axioms ports
#print axioms checked
#print axioms bounded
#print axioms Target.decoded

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected Form RX image path")
  let expected ← IO.ofExcept Target.image
  let actual ← IO.FS.readBinFile path
  unless actual.data == expected.toArray do
    throw (IO.userError "Form RX image differs from KSerialRx.Target.image")
  IO.println s!"RX: all {actual.size} Form bytes match KSerialRx.Target.image"
