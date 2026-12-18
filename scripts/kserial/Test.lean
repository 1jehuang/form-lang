import FormLang.Sys.KSerial

open FormLang.Sys FormLang.Sys.KSerial FormLang.Sys.X86PortMmio FormLang.Isa

-- Execute the actual interpreter, with adversarial samples in descending slots.
def start (samples : List Nat) (byte : UInt8) : MSt where
  regs := fun r => if r = 0 then byte.toNat else if r = 1 then samples.length else 999
  mem := fun i => if i = 0 then 777 else samples.reverse[i-1]?.getD 888

def check (samples : List Nat) (reads : Nat) (sent : Bool) : Bool :=
  let s := start samples 255
  match exec 1000 tx s with
  | none => false
  | some (t,k) => t.regs 16 == sent.toNat && t.regs 1 == 0 &&
      t.mem 0 == (if sent then 255 else 777) && k.get .load == reads && k.get .store == sent.toNat

#guard check [] 0 false
#guard check [0,0,0] 3 false
#guard check [0,0,32] 3 true
#guard check [32,0,32] 1 true
#guard check [0,32,32] 2 true

-- Every LSR byte, including TEMT-only, all unrelated bits, and THRE alone.
-- Exercise actual IN-mask projection through the interactive Form interpreter.
def probe (v : Nat) : Bool :=
  match invoke 0xa5 1 with
  | .rd .port 0x3fd .b8 k =>
    match k v with
    | .wr .port 0x3f8 .b8 0xa5 (.ret true) => v % 64 ≥ 32
    | .ret false => v % 64 < 32
    | _ => false
  | _ => false

#guard (List.range 256).all probe
#guard check (List.replicate 100 0) 100 false

-- Last poll succeeds even with all unrelated bits clear. Verify no
-- write on timeout, even when every other status bit is set.
def delayed (last : Nat) : Bool :=
  match invoke 0 2 with
  | .rd .port 0x3fd .b8 k =>
    match k 0xdf with
    | .rd .port 0x3fd .b8 j =>
      match j last with
      | .wr .port 0x3f8 .b8 0 (.ret true) => last == 32
      | .ret false => last == 0xdf
      | _ => false
    | _ => false
  | _ => false

#guard delayed 32 && delayed 0xdf
#guard match invoke 0xff 0 with | .ret false => true | _ => false

#print axioms FormLang.Sys.KSerial.transmit
#print axioms FormLang.Sys.KSerial.generated
#print axioms FormLang.Sys.KSerial.Target.decoded
#print axioms FormLang.Sys.KSerial.checked
#print axioms FormLang.Sys.KSerial.ports
#print axioms FormLang.Sys.KSerial.Target.emitted

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected Form TX image path")
  let expected ← IO.ofExcept Target.image
  let actual ← IO.FS.readBinFile path
  unless actual.data == expected.toArray do
    throw (IO.userError "Form TX image differs from KSerial.Target.image")
  IO.println s!"TX: all {actual.size} Form bytes match KSerial.Target.image"
