import FormLang.Sys.X86Trap

/-! Saved frame fields and outer-level IRETQ checks for 64-bit code. -/
namespace FormLang.Architecture.BootIret

structure Fields where
  rip : Nat
  cs : Nat
  rflags : Nat
  rsp : Nat
  ss : Nat

def canonB (a : Nat) : Bool := a < 2^47 || (2^64 - 2^47 ≤ a && a < 2^64)

theorem canonB_iff (a : Nat) : canonB a = true ↔ Sys.X86Trap.canonical a := by
  simp [canonB, Sys.X86Trap.canonical]

def present (w : Nat) : Bool := (w >>> 47) % 2 == 1
def dpl (w : Nat) : Nat := (w >>> 45) % 4
def sBit (w : Nat) : Bool := (w >>> 44) % 2 == 1
def typ (w : Nat) : Nat := (w >>> 40) % 16
def lBit (w : Nat) : Bool := (w >>> 53) % 2 == 1
def dBit (w : Nat) : Bool := (w >>> 54) % 2 == 1

/-- Selector usable through the GDT: non-null, TI = 0, inside the limit. -/
def selOk (limit sel : Nat) : Bool := sel / 8 != 0 && sel / 4 % 2 == 0 && sel / 8 * 8 + 7 ≤ limit

/-- Segment and RFLAGS checks of IRETQ from 64-bit mode returning to an outer
level (RPL(CS) > CPL) with a 64-bit code segment. -/
def segOk (g : Nat → Nat) (limit cpl cs ss rflags : Nat) : Bool :=
  let c := g (cs / 8)
  let s := g (ss / 8)
  let rpl := cs % 4
  selOk limit cs && cpl < rpl && present c && sBit c && 8 ≤ typ c &&
    (if typ c / 4 % 2 == 1 then dpl c ≤ rpl else dpl c == rpl) &&
    lBit c && !dBit c &&
    selOk limit ss && ss % 4 == rpl && present s && sBit s && typ s < 8 && typ s / 2 % 2 == 1 &&
    dpl s == rpl &&
    (rflags >>> 17) % 2 == 0 && (rflags >>> 1) % 2 == 1

def iretCheck (g : Nat → Nat) (limit cpl : Nat) (f : Fields) : Bool :=
  segOk g limit cpl f.cs f.ss f.rflags && canonB f.rip && canonB f.rsp

/-- New CPL, IF and IOPL after a successful IRETQ from CPL 0. -/
def iretOutcome (f : Fields) : Nat × Nat × Nat := (f.cs % 4, (f.rflags >>> 9) % 2, (f.rflags >>> 12) % 4)

end FormLang.Architecture.BootIret
