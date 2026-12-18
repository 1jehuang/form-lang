import FormLang.Sys.Exec
import FormLang.Ledger

/-!
# Memory-mapped I/O and device contracts

Devices sit behind a window of addresses. A store into the window is an MMIO
write; the device sees the ordered trace of such writes.

* `compile_straight`: for straight-line code the compiler emits exactly the
  source instructions, in order, one for one. So MMIO writes are never
  reordered, merged, duplicated or dropped on the way to the machine.
* `mmioTrace`: the device-visible write trace of a run.
* `putc`: a UART transmit statement; its trace is exactly one write of the byte,
  at exact cost.
* Device behaviour (what the UART does with a write) is hardware, not proof: it
  enters as a named ledger `Assumption`, and `putc_claim` is a ledgered `Claim`
  that states precisely what it rests on.
-/

set_option linter.deprecated false

namespace FormLang.Sys.Mmio
open Isa

/-- Instructions of straight-line code, in program order. -/
def basics : Stmt → List Basic
  | .basic b => [b]
  | .seq s t => basics s ++ basics t
  | _ => []

/-- **Order preservation.** Straight-line code compiles to exactly its source
instructions in source order. -/
theorem compile_straight : ∀ (s : Stmt), Straight s = true → compile s = (basics s).map .basic
  | .basic _, _ => rfl
  | .seq s t, h => by
    simp only [Straight, Bool.and_eq_true] at h
    simp [compile, basics, compile_straight s h.1, compile_straight t h.2]
  | .asm [], _ => rfl
  | .asm (_ :: _), h => by simp [Straight] at h
  | .ifz .., h => by simp [Straight] at h
  | .whilenz .., h => by simp [Straight] at h

/-- A device window `[base, base + size)`. -/
structure Window where
  base : Nat
  size : Nat

def Window.mem (w : Window) (a : Nat) : Bool := w.base ≤ a && a < w.base + w.size

/-- Device-visible writes of straight-line code from state `st`, in order. -/
def mmioTrace (w : Window) : List Basic → MSt → List (Nat × Nat)
  | [], _ => []
  | b :: bs, st =>
    let here := match b with
      | .st ra rs => if w.mem (st.regs ra) then [(st.regs ra, st.regs rs)] else []
      | _ => []
    here ++ mmioTrace w bs (execB b st)

/-- A device: state, and its reaction to each write. -/
structure Device where
  D : Type
  onWrite : D → Nat × Nat → D

def Device.run (dev : Device) (d : dev.D) (tr : List (Nat × Nat)) : dev.D := tr.foldl dev.onWrite d

/-! ## UART -/

def UART : Window := ⟨0x1000, 1⟩

/-- Transmit byte `c` using registers 16 (address) and 17 (value). -/
def putc (c : Nat) : Stmt :=
  .seq (.seq (.basic (.li 16 UART.base)) (.basic (.li 17 c))) (.basic (.st 16 17))

theorem putc_cost (c : Nat) : scost (putc c) = mk 3 0 1 0 0 := by simp_cost

theorem putc_code (c : Nat) :
    putc c = .seq (.seq (.basic (.li 16 UART.base)) (.basic (.li 17 c))) (.basic (.st 16 17)) :=
  rfl

/-- **Exactly one device write**, of byte `c`, from every state. -/
theorem putc_trace (c : Nat) (st : MSt) :
    mmioTrace UART (basics (putc c)) st = [(UART.base, c)] := by
  simp [putc_code, basics, mmioTrace, execB, upd, Window.mem, UART]

/-- The UART model: its state is the transmitted byte stream. -/
def uart : Device := ⟨List Nat, fun out w => out ++ [w.2]⟩

/-- The hardware assumption: the real UART behaves as `uart` on every trace. -/
def uartAssumption (hw : List (Nat × Nat) → List Nat) : Assumption :=
  ⟨"UART transmits each TX write in order", ∀ tr, hw tr = uart.run [] tr⟩

/-- **Ledgered device claim.** Running `putc c` transmits exactly `[c]`,
*assuming* the UART contract; the assumption is named in the claim's ledger. -/
def putc_claim (hw : List (Nat × Nat) → List Nat) (c : Nat) (st : MSt) : Claim where
  ledger := [uartAssumption hw]
  concl := hw (mmioTrace UART (basics (putc c)) st) = [c]
  proof := fun h => by
    have := h _ (List.mem_singleton.mpr rfl)
    simp only [uartAssumption] at this
    rw [this, putc_trace]; rfl

end FormLang.Sys.Mmio
