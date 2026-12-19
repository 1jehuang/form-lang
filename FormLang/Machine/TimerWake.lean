import FormLang.Machine.PackedTrap
import FormLang.Machine.KernelLink
import FormLang.Machine.ProcRAM

namespace FormLang.Machine.TimerWake
open Proc TrapReturn TrapStart

/- Stable executable mapping, valid CPL0 CS=8 SS=16 and fault-free stack.
Long mode saves original RSP before alignment. Only vector 32 can wake
HLT, with no further asynchronous events through CLI and RET. -/
def base (sp : Word) := UInt64.ofNat (sp.toNat / 16 * 16 - 176)
def words (sp : Word) (r : GPR) (ip flags : W) :=
  trap r (tailWords 32 0 ip 8 flags sp.toBitVec 16)
def tick : Word := 0x16d020
def saved (m : RAM) (sp : Word) (r : GPR) (ip flags : W) :=
  PackedTrap.writeFrame m (base sp) (words sp r ip flags)
def handler (m : RAM) (sp : Word) (r : GPR) (ip flags : W) :=
  route (words sp r ip flags) (readLE (saved m sp r ip flags) tick 8).toBitVec
def memory (m : RAM) (sp : Word) (r : GPR) (ip flags : W) : RAM :=
  writeLE (saved m sp r ip flags) tick (UInt64.ofBitVec (handler m sp r ip flags).ticks) 8

def normal (sp : Word) := 0x12d0c0 ≤ sp.toNat ∧ sp.toNat ≤ 0x16cff8
private theorem away (m : RAM) (a v b : Word)
    (ha : a.toNat + 8 ≤ 2^64) (hb : b.toNat + 8 ≤ 2^64)
    (h : a.toNat + 8 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat) :
    readLE (writeLE m a v 8) b 8 = readLE m b 8 := by
  apply read_write_away
  intro i hi j hj e
  have t := congrArg UInt64.toNat e
  simp only [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show i < 2^64 by omega),
    Nat.mod_eq_of_lt (show j < 2^64 by omega)] at t
  omega

private theorem outside (m : RAM) (a b : Word) (xs : Words)
    (ha : a.toNat + 8*xs.length < 2^64) (hb : b.toNat + 8 ≤ 2^64)
    (h : a.toNat + 8*xs.length ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat) :
    readLE (PackedTrap.writeFrame m a xs) b 8 = readLE m b 8 := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons] at ha h
    rw [PackedTrap.writeFrame, away _ _ _ _ (by omega) hb (by omega)]
    have e : (a+8).toNat = a.toNat + 8 := by rw [UInt64.toNat_add, show (8 : Word).toNat = 8 by rfl]; omega
    exact ih _ (by omega) (by omega)

/-- None denotes no completed RET, not an eventual-delivery promise. -/
def run (addr : Nat) (irq : Bool) (m : RAM) (sp : Word) (r : GPR) (flags : W) :=
  if irq then
    let out := memory m sp r (BitVec.ofNat 64 (addr+2)) (flags ||| 512)
    let frame := PackedTrap.view out (base sp)
    let old := UInt64.ofBitVec (frame 160)
    some (out, (restore frame false).regs, frame 136, frame 152 &&& ~~~(512 : W),
      readLE out old 8, old + 8)
  else none

theorem halted (addr : Nat) (m : RAM) (sp : Word) (r : GPR) (flags : W) : run addr false m sp r flags = none := rfl

theorem effects (m : RAM) (sp : Word) (r : GPR) (ip flags : W) (h : normal sp) :
    let out := memory m sp r ip flags
    let x := handler m sp r ip flags
    x.pc = 0x10057a ∧ x.portWrite = some (32,32) ∧
    (readLE out tick 8).toBitVec = (readLE m tick 8).toBitVec + 1 ∧
    readLE out sp 8 = readLE m sp 8 ∧
    ∀ i < 22, PackedTrap.view out (base sp) (8*i) = TrapStart.view (words sp r ip flags) (8*i) := by
  intro out x
  unfold normal at h
  have b : (base sp).toNat = sp.toNat / 16 * 16 - 176 := by
    rw [base, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have t : tick.toNat = 0x16d020 := rfl
  have l : (words sp r ip flags).length = 22 := rfl
  have s : readLE (saved m sp r ip flags) tick 8 = readLE m tick 8 :=
    outside _ _ _ _ (by omega) (by omega) (by omega)
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · unfold out memory
    rw [read_write_q]
    change (readLE (saved m sp r ip flags) tick 8).toBitVec + 1 = _
    rw [s]
  · unfold out memory
    rw [away _ _ _ _ (by omega) (by omega) (by omega)]
    exact outside _ _ _ _ (by omega) (by omega) (by omega)
  · intro i hi
    refine Eq.trans ?_ (PackedTrap.serialized m (base sp) (words sp r ip flags) (Nat.le_of_eq l) i (by omega))
    have e : (base sp + UInt64.ofNat (8*i)).toNat = (base sp).toNat + 8*i := by
      rw [UInt64.toNat_add, UInt64.toNat_ofNat']; omega
    unfold out memory PackedTrap.view
    rw [away _ _ _ _ (by omega) (by omega) (by omega)]
    rfl

/-- On a timer wake the interrupted frame is recovered before CLI and RET.
The word popped as code address is the original caller's, not a supplied PC. -/
theorem wake {i f k} (ok : Kernel.Certified i f k) (m : RAM) (sp : Word)
    (r : GPR) (flags : W) (h : normal sp) :
    RawControl.fetch f k.raw.idle 4 = #[0xfb,0xf4,0xfa,0xc3] ∧
    let ip := BitVec.ofNat 64 (k.raw.idle+2)
    let out := memory m sp r ip (flags ||| 512)
    run k.raw.idle true m sp r flags = some (out,r,ip,(flags ||| 512) &&& ~~~(512 : W),
      readLE m sp 8,sp + 8) ∧
    (readLE out tick 8).toBitVec = (readLE m tick 8).toBitVec + 1 := by
  refine ⟨RawControl.decoded ok.control .idle (by intro e; contradiction),?_⟩
  intro ip out
  have z := effects m sp r ip (flags ||| 512) h
  have e := z.2.2.2.2
  let fr := PackedTrap.view out (base sp)
  have a : fr 160 = sp.toBitVec := e 20 (by decide)
  have b : fr 136 = ip := e 17 (by decide)
  have c : fr 152 = flags ||| 512 := e 19 (by decide)
  have d : (restore fr false).regs = r := by
    have reads : (restore fr false).regs = fun x => fr (8*x.ctorIdx) := by
      funext x; cases x <;> rfl
    rw [reads]
    funext x
    exact (e x.ctorIdx (by cases x <;> decide)).trans (by cases x <;> rfl)
  refine ⟨?_,z.2.2.1⟩
  change some (out,(restore fr false).regs,fr 136,fr 152 &&& ~~~(512 : W),
    readLE out (UInt64.ofBitVec (fr 160)) 8,UInt64.ofBitVec (fr 160)+8) = _
  rw [a,b,c,d,show UInt64.ofBitVec sp.toBitVec = sp by rfl,show readLE out sp 8 = _ from z.2.2.2.1]

end FormLang.Machine.TimerWake
