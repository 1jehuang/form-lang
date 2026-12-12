import FormLang.Sys.X86Trap

/-!
# Byte lowering for a supported non-SysV trap envelope

Intel SDM, order 325462 revision 084, Vol. 2 opcode entries PUSH, POP,
SWAPGS, IRET/IRETD/IRETQ, SYSRET. Decoder is a trusted reading of that
specification, not a hardware semantics proof. Execution reuses the explicitly
restricted, slot-addressed `Sys.X86Trap` model. In particular there is no new
claim about descriptor validation, stack faults, or real-address scaling.

RSP is deliberately not a GPR operand. GS loads/stores and arbitrary bodies
are not encoded. The IRQ envelope has an explicit external body seam.
-/
namespace FormLang.Backend.X64Trap

open FormLang.Sys.X86Trap

inductive Reg where
  | rax
  | rcx
  | rdx
  | rbx
  | rbp
  | rsi
  | rdi
  | r8
  | r9
  | r10
  | r11
  | r12
  | r13
  | r14
  | r15
  deriving DecidableEq, Repr

def Reg.num : Reg → Nat
  | .rax => 0
  | .rcx => 1
  | .rdx => 2
  | .rbx => 3
  | .rbp => 5
  | .rsi => 6
  | .rdi => 7
  | .r8 => 8
  | .r9 => 9
  | .r10 => 10
  | .r11 => 11
  | .r12 => 12
  | .r13 => 13
  | .r14 => 14
  | .r15 => 15

inductive Op where
  | swapgs
  | push (r : Reg)
  | pop (r : Reg)
  | iretq
  | sysretq
  deriving DecidableEq, Repr

/-- Only canonical encodings, all in 64-bit mode. -/
def encode : Op → List UInt8
  | .swapgs => [0x0f, 0x01, 0xf8]
  | .iretq => [0x48, 0xcf]
  | .sysretq => [0x48, 0x0f, 0x07]
  | .push .rax => [0x50]
  | .push .rcx => [0x51]
  | .push .rdx => [0x52]
  | .push .rbx => [0x53]
  | .push .rbp => [0x55]
  | .push .rsi => [0x56]
  | .push .rdi => [0x57]
  | .push .r8 => [0x41, 0x50]
  | .push .r9 => [0x41, 0x51]
  | .push .r10 => [0x41, 0x52]
  | .push .r11 => [0x41, 0x53]
  | .push .r12 => [0x41, 0x54]
  | .push .r13 => [0x41, 0x55]
  | .push .r14 => [0x41, 0x56]
  | .push .r15 => [0x41, 0x57]
  | .pop .rax => [0x58]
  | .pop .rcx => [0x59]
  | .pop .rdx => [0x5a]
  | .pop .rbx => [0x5b]
  | .pop .rbp => [0x5d]
  | .pop .rsi => [0x5e]
  | .pop .rdi => [0x5f]
  | .pop .r8 => [0x41, 0x58]
  | .pop .r9 => [0x41, 0x59]
  | .pop .r10 => [0x41, 0x5a]
  | .pop .r11 => [0x41, 0x5b]
  | .pop .r12 => [0x41, 0x5c]
  | .pop .r13 => [0x41, 0x5d]
  | .pop .r14 => [0x41, 0x5e]
  | .pop .r15 => [0x41, 0x5f]

/-- Independent opcode-table decoder. Trailing bytes are returned untouched.
Other encodings (including PUSH/POP RSP) are rejected, not executed as no-ops. -/
def decode : List UInt8 → Option (Op × List UInt8)
  | 0x0f :: 0x01 :: 0xf8 :: t => some (.swapgs, t)
  | 0x48 :: 0xcf :: t => some (.iretq, t)
  | 0x48 :: 0x0f :: 0x07 :: t => some (.sysretq, t)
  | 0x50 :: t => some (.push .rax, t)
  | 0x51 :: t => some (.push .rcx, t)
  | 0x52 :: t => some (.push .rdx, t)
  | 0x53 :: t => some (.push .rbx, t)
  | 0x55 :: t => some (.push .rbp, t)
  | 0x56 :: t => some (.push .rsi, t)
  | 0x57 :: t => some (.push .rdi, t)
  | 0x41 :: 0x50 :: t => some (.push .r8, t)
  | 0x41 :: 0x51 :: t => some (.push .r9, t)
  | 0x41 :: 0x52 :: t => some (.push .r10, t)
  | 0x41 :: 0x53 :: t => some (.push .r11, t)
  | 0x41 :: 0x54 :: t => some (.push .r12, t)
  | 0x41 :: 0x55 :: t => some (.push .r13, t)
  | 0x41 :: 0x56 :: t => some (.push .r14, t)
  | 0x41 :: 0x57 :: t => some (.push .r15, t)
  | 0x58 :: t => some (.pop .rax, t)
  | 0x59 :: t => some (.pop .rcx, t)
  | 0x5a :: t => some (.pop .rdx, t)
  | 0x5b :: t => some (.pop .rbx, t)
  | 0x5d :: t => some (.pop .rbp, t)
  | 0x5e :: t => some (.pop .rsi, t)
  | 0x5f :: t => some (.pop .rdi, t)
  | 0x41 :: 0x58 :: t => some (.pop .r8, t)
  | 0x41 :: 0x59 :: t => some (.pop .r9, t)
  | 0x41 :: 0x5a :: t => some (.pop .r10, t)
  | 0x41 :: 0x5b :: t => some (.pop .r11, t)
  | 0x41 :: 0x5c :: t => some (.pop .r12, t)
  | 0x41 :: 0x5d :: t => some (.pop .r13, t)
  | 0x41 :: 0x5e :: t => some (.pop .r14, t)
  | 0x41 :: 0x5f :: t => some (.pop .r15, t)
  | _ => none

theorem decode_encode (i : Op) (tail : List UInt8) :
    decode (encode i ++ tail) = some (i, tail) := by
  cases i with
  | push r => cases r <;> rfl
  | pop r => cases r <;> rfl
  | swapgs => rfl
  | iretq => rfl
  | sysretq => rfl

def bytes (code : List Op) : List UInt8 := code.flatMap encode

def eval : Op → St → Option St
  | .swapgs => step .swapgs
  | .push r => step (.push r.num)
  | .pop r => step (.pop r.num)
  | .iretq => term .iretq
  | .sysretq => term .sysretq

/-- Fuel counts instructions, not bytes. Zero fuel requires exact exhaustion.
This executable decoder runner rejects truncation and unsupported bytes. -/
def runBytes : Nat → List UInt8 → St → Option St
  | 0, b, s => if b.isEmpty then some s else none
  | n + 1, b, s => do
      let (i, tail) ← decode b
      let t ← eval i s
      runBytes n tail t

def runOps : List Op → St → Option St
  | [], s => some s
  | i :: code, s => (eval i s).bind (runOps code)

theorem bytes_execute (code : List Op) (s : St) :
    runBytes code.length (bytes code) s = runOps code s := by
  induction code generalizing s with
  | nil => rfl
  | cons i code ih =>
      simp only [List.length_cons, bytes, List.flatMap_cons, runBytes,
        decode_encode, runOps]
      change ((eval i s).bind (fun t => runBytes code.length (bytes code) t)) = _
      simp only [ih]

/-- Match the real boot.S save order, not the distinct allGpr list order. -/
def bootRegs : List Reg :=
  [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp,
   .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15]

def save (rs : List Reg) : List Op := rs.map .push
def restore (rs : List Reg) : List Op := rs.reverse.map .pop

theorem run_save (rs : List Reg) (s : St) :
    runOps (save rs) s = run (pushes (rs.map Reg.num)) s := by
  induction rs generalizing s with
  | nil => rfl
  | cons r rs ih =>
      simp only [save, List.map_cons, runOps, eval, pushes, run]
      exact ih _

theorem run_restore (rs : List Reg) (s : St) :
    runOps (restore rs) s = run (pops (rs.map Reg.num)) s := by
  have aux : ∀ (xs : List Reg) (t : St),
      runOps (xs.map Op.pop) t = run (xs.map (fun r => Ins.pop r.num)) t := by
    intro xs t
    induction xs generalizing t with
    | nil => rfl
    | cons r xs ih =>
        simp only [List.map_cons, runOps, eval, run]
        exact ih _
  simpa [restore, pops, List.map_reverse, List.map_map, Function.comp_def] using aux rs.reverse s

/-- The encoded prefix/suffix are executed, while the body remains an explicit
state transformer with the original KBody contract, not fabricated call bytes. -/
def irqBytesRun (rs : List Reg) (f : St → Option St) (s : St) : Option St := do
  let t ← runBytes 1 (bytes [.swapgs]) s
  let t ← runBytes rs.length (bytes (save rs)) t
  let t ← f t
  let t ← runBytes rs.length (bytes (restore rs)) t
  runBytes 2 (bytes [.swapgs, .iretq]) t

theorem irq_bytes_refine (rs : List Reg) (f : St → Option St) (s : St) :
    irqBytesRun rs f s = (irqStub (rs.map Reg.num) f).run s := by
  have hs (t : St) : runBytes rs.length (bytes (save rs)) t =
      run (pushes (rs.map Reg.num)) t := by
    simpa [save] using (bytes_execute (save rs) t).trans (run_save rs t)
  have hr (t : St) : runBytes rs.length (bytes (restore rs)) t =
      run (pops (rs.map Reg.num)) t := by
    simpa [restore] using (bytes_execute (restore rs) t).trans (run_restore rs t)
  have hfirst (t : St) : runBytes 1 (bytes [.swapgs]) t = step .swapgs t := by
    simpa [runOps, eval] using bytes_execute [.swapgs] t
  have hlast (t : St) : runBytes 2 (bytes [.swapgs, .iretq]) t =
      (step .swapgs t).bind (term .iretq) := by
    simpa [runOps, eval] using bytes_execute [.swapgs, .iretq] t
  simp only [irqBytesRun, hs, hr, hfirst, hlast, NR.run, irqStub]
  simp only [run, run_append, step, Option.bind_assoc, Option.bind_some]
  rfl

/-- Inherits the original theorem's precise assumptions and abstract model.
It does not assert that boot.S implements this GS-based envelope. -/
theorem irq_bytes_roundtrip (rs : List Reg) (f : St → Option St)
    (handler : Nat) (gf : Nat → Nat)
    (hf : KBody (rs.length + 5) [] f) (ht : Total f) (s : St)
    (hu : cpl s = 3) (hc : canonical s.rip) (hk : rs.length + 5 ≤ s.rsp0) :
    ∃ fin, irqBytesRun rs f (deliver handler gf s) = some fin ∧
      (∀ q ∈ rs.map Reg.num, fin.gpr q = s.gpr q) ∧
      fin.rsp = s.rsp ∧ fin.rip = s.rip ∧ fin.rflags = s.rflags ∧
      fin.cs = s.cs ∧ fin.ss = s.ss ∧ cpl fin = 3 ∧
      fin.gs = s.gs ∧ fin.kgs = s.kgs := by
  rw [irq_bytes_refine]
  exact irq_roundtrip (rs.map Reg.num) f handler gf
    (by simpa using hf) ht s hu hc (by simpa using hk)

example : decode [0x54] = none := rfl
example : decode [0x0f, 0x07] = none := rfl
example : runBytes 1 (bytes [.swapgs]) u0 = none := rfl
example : decode [0x0f, 0x01] = none := rfl
example : runBytes 0 [0x48, 0xcf] u0 = none := rfl

end FormLang.Backend.X64Trap
