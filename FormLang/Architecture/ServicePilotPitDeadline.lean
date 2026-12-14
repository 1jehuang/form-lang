import FormLang.Architecture.ServicePilotPorts
import FormLang.Architecture.ServiceTimerChain

/-! # PIT deadline for timer-only SERVICE histories

From the exact port trace of `ServicePilotPorts` we decode the programmed
8254 channel-0 command and divisor. The tick period in PIT input clocks is
taken from the 8254 specification for mode 2 (rate generator): one IRQ0 edge
every `divisor` input clocks. That is a named premise (`RateGenerator`), as is
delivery of every programmed tick as the next timer call (`Delivered`).
Neither is derived from the machine. Bounds are then in PIT input clocks.

Gap (in-flight supervisor work): `ServiceInterrupts` starts every timer at a
normalized *user* interrupt (`Incoming`) and assumes non-nested execution.
No existing model lets IRQ0 land during a serial commit or a reply, and the
repository has no mailbox retry/release proof for such a cancellation
(`ServiceCertificate.release_iff` is a pure wire decoder). So cancellation
is out of scope here: the statements below hold only for timers delivered in
user mode, which is exactly what `ServiceTimerChain.Chain` requires. -/
namespace FormLang.Architecture.ServicePilotPitDeadline
open Backend.X64 ServicePilotPorts ServiceTimerChain ServicePreempt ServiceInterrupts

/-- Decode a channel-0, lobyte/hibyte, mode-2, binary programming sequence. -/
def divisor : ServicePilotPorts.Trace → Option Nat
  | [(0x43,0x34),(0x40,lo),(0x40,hi)] => some (lo.toNat + 256 * hi.toNat)
  | _ => none

theorem pit_divisor : divisor pit = some 59659 := by decide

/-- The programmed PIT bytes are bytes 4..6 of the exact fragment trace. -/
theorem programmed {b : ByteArray} (ok : check b) (al ah : UInt8) (dx : UInt16) :
    ∃ t, run (b.extract 0x10c9 0x1116).data.toList al ah dx = some t ∧
      divisor ((t.drop 4).take 3) = some 59659 :=
  ⟨_, trace ok al ah dx, by decide⟩

/-- PIC: the final OCW1 to the master leaves only IRQ0 unmasked, slave masked,
master base vector 32 (the `vector = 32` timer of `ServiceInterrupts`). -/
theorem pic_irq0 : pic.getLast? = some (0x21,0xfe) ∧ (0x21,32) ∈ pic ∧ (0xa1,0xff) ∈ pic := by
  decide

/-- 8254 mode-2 specification premise: period in input clocks equals the divisor. -/
def RateGenerator (period : Nat) := divisor pit = some period

theorem period_eq {period : Nat} (h : RateGenerator period) : period = 59659 := by
  rw [RateGenerator, pit_divisor] at h; exact (Option.some.inj h).symm

/-- Named delivery premise: call `k` of the run is the `k+1`-th programmed
tick after programming at time `start` (no lost, merged or extra ticks). -/
def Delivered (length : Nat) (period start : Nat) (time : Nat → Nat) :=
  ∀ k, k < length → time k = start + (k+1) * period

variable {length : Nat} {run : BootProgress.Execution length} {irq : Nat → XSt}

/-- Deadline: tenant `i` with initial budget `q` stops at some call `n` that
is its own `≤ q`-th timer, within `limit ≤ min(total, 2q)` deliveries overall,
hence by PIT clock `start + limit * 59659 ≤ start + 2q * 59659`. -/
theorem deadline (c : Chain run irq) (credit : Credit irq) (i : Bool)
    (enough : limit run irq i ≤ length ∨ ∃ n, n < length ∧ (run.output n).mem BootPair.result = 0)
    {period start : Nat} {time : Nat → Nat}
    (rate : RateGenerator period) (deliv : Delivered length period start time) :
    ∃ n, Stop run irq i n ∧ turns run i n + 1 ≤ budget (irq 0) i ∧
      n + 1 ≤ limit run irq i ∧ limit run irq i ≤ 2 * budget (irq 0) i ∧
      time n ≤ start + limit run irq i * 59659 ∧
      time n ≤ start + 2 * budget (irq 0) i * 59659 := by
  obtain ⟨n,lt,s⟩ := c.bounded credit i enough
  have hp := period_eq rate
  subst hp
  have own : turns run i n + 1 ≤ budget (irq 0) i := by have := s.debit; omega
  have lim : limit run irq i ≤ 2 * budget (irq 0) i :=
    Nat.le_trans (Nat.min_le_right _ _) (Nat.sub_le _ _)
  have t := deliv n s.index
  have m1 : (n+1) * 59659 ≤ limit run irq i * 59659 := Nat.mul_le_mul_right _ lt
  have m2 : limit run irq i * 59659 ≤ 2 * budget (irq 0) i * 59659 := Nat.mul_le_mul_right _ lim
  exact ⟨n,s,own,lt,lim,by omega,by omega⟩

end FormLang.Architecture.ServicePilotPitDeadline
