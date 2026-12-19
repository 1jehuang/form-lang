import FormLang.Machine.Proc

namespace FormLang.Machine.RawConsole
open Proc

/- Long mode, stable flat readable source, permitted port I/O and CLI, no
   faults or interference. Only device effects through RET or first HLT.
   A monitor need not permit execution to continue after any OUT. -/
inductive Event where
  | byte (port data : UInt8)
  | dword (port : UInt8) (data : UInt32)
  deriving DecidableEq, Repr

def serial := Event.byte 0xe9

/-- Forward REP after CLD, indexed by completed and remaining transfers. -/
def rep (m : RAM) (s : Word) (i : Nat) : Nat → List Event
  | 0 => []
  | n+1 => serial (m (s + UInt64.ofNat i)) :: rep m s (i+1) n

theorem rep_trace (m : RAM) (s : Word) (i n : Nat) :
    rep m s i n = (List.range' i n).map (fun j => serial (m (s + UInt64.ofNat j))) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp [rep, List.range', ih]

inductive Op where
  | al (v : UInt8) | outB | zero | edi | outD (port : UInt8)
  | count | edx | shr | dx (v : UInt8) | cld | outs | cli | dil | cmp | above | inc
  | ret | hlt | back

def Op.code : Op → List UInt8
  | .al v => [0xb0,v]
  | .outB => [0xe6,0xe9]
  | .zero => [0x31,0xc0]
  | .edi => [0x89,0xf8]
  | .outD p => [0xe7,p]
  | .count => [0x89,0xd1]
  | .edx => [0x89,0xd0]
  | .shr => [0xc1,0xe8,8]
  | .dx v => [0xba,v,0,0,0]
  | .cld => [0xfc]
  | .outs => [0xf3,0x6e]
  | .cli => [0xfa]
  | .dil => [0x40,0x0f,0xb6,0xc7]
  | .cmp => [0x39,0xd0]
  | .above => [0x0f,0x47,0xc2]
  | .inc => [0xff,0xc0]
  | .ret => [0xc3]
  | .hlt => [0xf4]
  | .back => [0xeb,0xfd]

def record (tag : UInt8) : List Op := [.al tag,.outB,.al 1,.outB,.zero,.outB,.edi,.outB]
def putByte := record 3 ++ [.ret]
def burstBytes : List Op := [.edi,.outD 0xe8,.ret]
def debugBytes : List Op := [.edi,.outB,.count,.edx,.outB,.shr,.outB,.dx 0xe9,.cld,.outs,.ret]
def bootStop : List Op := [.hlt,.back]
def kHalt : List Op := [.cli] ++ record 4 ++ [.dil,.dx 126,.cmp,.above,.inc,.outD 0xf4] ++ bootStop

def bytes := ((putByte ++ burstBytes ++ debugBytes ++ kHalt).flatMap Op.code).toArray

def accept (f : Array UInt8) (base : Nat) : Bool :=
  base >= 0xff000 && f.extract (base - 0xff000) (base - 0xff000 + bytes.size) == bytes

theorem admitted (f : Array UInt8) (base : Nat) (h : accept f base = true) :
    0xff000 ≤ base ∧ f.extract (base - 0xff000) (base - 0xff000 + bytes.size) = bytes := by
  simpa [accept] using h

/-- Trace projection. The only OUTSB site follows MOV EDX,E9 and CLD.
    Its updated registers are dead at RET. -/
def run (m : RAM) (r : Regs) (a d c : UInt32) (gt : Bool) : List Op → List Event
  | [] => []
  | op :: xs => match op with
    | .al v => run m r ((a &&& 0xffffff00) ||| v.toUInt32) d c gt xs
    | .outB => serial a.toUInt8 :: run m r a d c gt xs
    | .zero => run m r 0 d c false xs
    | .edi => run m r (r .di).toUInt32 d c gt xs
    | .outD p => .dword p a :: run m r a d c gt xs
    | .count => run m r a d d gt xs
    | .edx => run m r d d c gt xs
    | .shr => run m r (a >>> 8) d c gt xs
    | .dx v => run m r a v.toUInt32 c gt xs
    | .outs => rep m (r .si) 0 c.toNat ++ run m r a d 0 gt xs
    | .cld | .cli => run m r a d c gt xs
    | .dil => run m r (r .di).toUInt8.toUInt32 d c gt xs
    | .cmp => run m r a d c (decide (a > d)) xs
    | .above => run m r (if gt then d else a) d c gt xs
    | .inc => run m r (a+1) d c gt xs
    | .ret | .hlt | .back => []

def trace (m : RAM) (r : Regs) := run m r (r .ax).toUInt32 (r .dx).toUInt32 (r .cx).toUInt32 false

private theorem low (a : UInt32) (v : UInt8) :
    ((a &&& 0xffffff00) ||| v.toUInt32).toUInt8 = v := by apply UInt8.toNat_inj.mp; simp <;> omega
private theorem trunc (v : Word) : v.toUInt32.toUInt8 = v.toUInt8 := by apply UInt8.toNat_inj.mp; simp <;> omega

theorem put_result (m : RAM) (r : Regs) : trace m r putByte =
    [serial 3,serial 1,serial 0,serial (r .di).toUInt8] := by
  simp only [trace, putByte, record, List.cons_append, List.nil_append, run, low, trunc]
  rfl

theorem burst_result (m : RAM) (r : Regs) : trace m r burstBytes =
    [.dword 0xe8 (r .di).toUInt32] := by simp [trace, burstBytes, run]

def header (ch : Word) (n : UInt32) :=
  [serial ch.toUInt8, serial n.toUInt8, serial (n >>> 8).toUInt8]

theorem debug_result (m : RAM) (r : Regs) : trace m r debugBytes =
    header (r .di) (r .dx).toUInt32 ++ ((List.range' 0 (r .dx).toUInt32.toNat).map
      fun i => serial (m (r .si + UInt64.ofNat i))) := by
  simp [trace, debugBytes, run, header, rep_trace]

theorem debug_size (m : RAM) (r : Regs) :
    (trace m r debugBytes).length = 3 + (r .dx).toUInt32.toNat := by
  simp [debug_result, header]; omega

theorem debug_zero (m : RAM) (r : Regs) (h : (r .dx).toUInt32 = 0) :
    trace m r debugBytes = [serial (r .di).toUInt8,serial 0,serial 0] := by
  rw [debug_result,h]; rfl

def exitWord (status : UInt8) : UInt32 := (if status.toUInt32 ≤ 126 then status.toUInt32 else 126) + 1

private theorem cap (s : UInt8) :
    (if s.toUInt32 > 126 then (126 : UInt32) else s.toUInt32) + 1 = exitWord s := by
  unfold exitWord
  simp only [gt_iff_lt, UInt32.lt_iff_toNat_lt, UInt32.le_iff_toNat_le, ← Nat.not_le, ite_not]

theorem halt_result (m : RAM) (r : Regs) : trace m r kHalt =
    [serial 4,serial 1,serial 0,serial (r .di).toUInt8,.dword 0xf4 (exitWord (r .di).toUInt8)] := by
  simp only [trace,kHalt,record,bootStop,List.cons_append,List.nil_append,run,low,trunc,decide_eq_true_eq]
  exact congrArg (fun x => [serial 4,serial 1,serial 0,serial (r .di).toUInt8,Event.dword 0xf4 x]) (cap (r .di).toUInt8)

theorem exit_bounds (s : UInt8) : 1 ≤ exitWord s ∧ exitWord s ≤ 127 := by
  unfold exitWord
  split <;> simp_all [UInt32.le_iff_toNat_le] <;> omega

/-- Relative displacement FD is -3 from the end of HLT; JMP rel8. -/
theorem back_edge (pc : Int) :
    bootStop.flatMap Op.code = [0xf4,0xeb,0xfd] ∧
    pc + (bootStop.flatMap Op.code).length + (0xfd - 256 : Int) = pc := by
  refine ⟨rfl, ?_⟩
  change pc + 3 + (-3) = pc
  omega

/-- Each optional wake resumes at JMP. No wake is promised. -/
def stopTrace (m : RAM) (r : Regs) : Nat → List Event
  | 0 => trace m r bootStop
  | n+1 => trace m r bootStop ++ stopTrace m r n

theorem stop_silent (m : RAM) (r : Regs) (n : Nat) : stopTrace m r n = [] := by
  induction n <;> simp_all [stopTrace,trace,bootStop,run]

end FormLang.Machine.RawConsole
