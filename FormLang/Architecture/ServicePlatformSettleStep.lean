import FormLang.Architecture.ServicePlatformSettleABI
import FormLang.Architecture.ServicePlatformSettleDecode
import FormLang.Architecture.ServicePlatformFrontStep

/-! The linked end_service caller after reset. As in the handler we use
    flat aligned words. Each REPE comparison is separately interruptible
    in the trace accounting, not a claim about clocks or retired opcodes.
    The nested CALLs push real return words. The final RET reads the caller
    word, with its warm translation checked separately. -/
namespace FormLang.Architecture.ServicePlatformSettleStep
open Backend.X64 BootByteWalk ServicePlatformSettleDecode
open BootSerialReturn (S)
open ServicePlatformInitABI (flags)
open ServicePlatformFrontStep (cmp)

def scanWord (x : XSt) :=
  let a := x.r 7
  let d := if x.df then (a + 2^64 - 8) % 2^64 else (a + 8) % 2^64
  let y := cmp (Dispatch.Low.touch x a) (x.r 0) (x.m.mem a)
  (y.set 7 d).set 1 (x.r 1 - 1)

def act (op : Op) (len : Nat) (s : S) : S :=
  let nx := s.pc + len
  let x := s.x
  match op with
  | .reload =>
    let a := x.r 3 + 24
    {s with pc := nx, x := (Dispatch.Low.touch x a).set 7 (x.m.mem a)}
  | .count => {s with pc := nx, x := x.set 1 1024}
  | .zero => {s with pc := nx, x := flags (x.set 0 0) false true}
  | .scan =>
    if x.r 1 = 0 then {s with pc := nx} else
    let y := scanWord x
    {s with pc := if y.zf && y.r 1 != 0 then s.pc else nx, x := y}
  | .jne target => {s with pc := if x.zf then nx else target}
  | .job v => {s with pc := nx, x := cmp x (x.r 3) v}
  | .select v =>
    {s with pc := nx, x := Dispatch.Low.put (Dispatch.Low.touch x 0x4001e0) 0x4001e0 v}
  | .epoch => {s with pc := nx, x := flags (x.set 7 0) false true}
  | .charge a => {s with pc := nx, x := (Dispatch.Low.touch x a).set 6 (x.m.mem a)}
  | .account => {s with pc := nx, x := x.set 2 0x400000}
  | .call target => {s with pc := target, x := BootCallSite.call x nx}
  | .one => {s with pc := nx, x := cmp x (x.r 0) 1}
  | .check a v => {s with pc := nx, x := cmp (Dispatch.Low.touch x a) (x.m.mem a) v}
  | .test => {s with pc := nx, x := flags x false (decide (x.r 0 % 2^64 = 0))}
  | .go target => {s with pc := target}
  | .add =>
    let n := x.r RSP + 8
    {s with pc := nx, x := flags (x.set RSP (n % 2^64)) (decide (2^64 ≤ n)) (decide (n % 2^64 = 0))}
  | .ret => {s with pc := x.m.mem (x.r RSP), x := exec1 .ret x}

abbrev Path (m : Bytes) := ServicePlatformControl.Path (fetch m) act
abbrev run (m : Bytes) := ServicePlatformControl.run (fetch m) act

def block (i : Bool) : Nat := if i then 0x1005c4 else 0x10053e
def second (i : Bool) : Nat := if i then 0x10061b else 0x100595

def atPC (t : S) (x : XSt) (pc : Nat) : S := ⟨x,pc,t.reads,t.log⟩

end FormLang.Architecture.ServicePlatformSettleStep
