import Std

/-!
# Experiment (G7): port I/O and MMIO intrinsics with device specs

Intrinsics `rd`/`wr` over two address spaces:

* `port`: IN/OUT (Intel SDM vol. 2, IN/OUT): 16-bit port number, 8/16/32-bit
  operands. There is no 64-bit port access, so `b64` port accesses are
  rejected statically.
* `mmio`: UC loads/stores of 8/16/32/64 bits. Only naturally aligned accesses
  are admitted (misaligned UC accesses may be split by hardware, SDM vol. 3
  §11.3, so they are left out rather than given a meaning).

A `DeviceSpec` is a *relation*: reads may have side effects and nondeterministic
results, writes may have any effect the datasheet allows. Guarantees are proved
for every device behaviour the spec admits; nothing beyond it is assumed.

* `run_reads_fit`: every value a read returns fits its access width.
* `no_read_merge`, `no_write_merge`: two equal reads (writes) are not one read
  (write). A compiler may not merge, duplicate or drop intrinsics; together
  with `Sys.Mmio.compile_straight` this is the order-preservation obligation.
* `putc_spec`: a 16550 transmit with LSR polling (TI PC16550D datasheet,
  SNLS378C, LSR bit 5 = THRE) sends exactly `c` on success and nothing on
  timeout, in every allowed world. `blind_write_unsafe`: without polling some
  allowed world drops the byte.

Not imported by production modules. Build with
`lake env lean FormLang/Experiments/X86PortMmio.lean`.
-/

namespace FormLang.Experiments.X86PortMmio

inductive Width | b8 | b16 | b32 | b64
  deriving DecidableEq, Repr

def Width.bytes : Width → Nat | .b8 => 1 | .b16 => 2 | .b32 => 4 | .b64 => 8
def Width.fits (w : Width) (v : Nat) : Prop := v < 2 ^ (8 * w.bytes)

inductive Space | port | mmio
  deriving DecidableEq, Repr

/-- Statically admitted accesses. -/
def admitted : Space → Nat → Width → Bool
  | .port, a, w => a < 2 ^ 16 && w != .b64
  | .mmio, a, w => a % w.bytes == 0

/-- A device datasheet as a relation over device state. `name` cites the
versioned document the relation transcribes. -/
structure DeviceSpec (S : Type) where
  name : String
  read : S → Space → Nat → Width → Nat → S → Prop
  write : S → Space → Nat → Width → Nat → S → Prop
  read_fits : ∀ s sp a w v s', read s sp a w v s' → w.fits v

/-- Device-observable events, in program order. -/
inductive Event
  | rd (sp : Space) (a : Nat) (w : Width) (v : Nat)
  | wr (sp : Space) (a : Nat) (w : Width) (v : Nat)
  deriving DecidableEq, Repr

/-- Programs over the intrinsics. Later accesses may depend on read results. -/
inductive Prog (α : Type)
  | ret (x : α)
  | rd (sp : Space) (a : Nat) (w : Width) (k : Nat → Prog α)
  | wr (sp : Space) (a : Nat) (w : Width) (v : Nat) (k : Prog α)

/-- Every run allowed by the device spec. Non-admitted accesses have no run. -/
inductive Run {S : Type} (D : DeviceSpec S) {α : Type} : S → Prog α → List Event → α → S → Prop
  | ret (s x) : Run D s (.ret x) [] x s
  | rd {s s₁ s₂ sp a w v k tr x} (ok : admitted sp a w = true)
      (h : D.read s sp a w v s₁) (rest : Run D s₁ (k v) tr x s₂) :
      Run D s (.rd sp a w k) (.rd sp a w v :: tr) x s₂
  | wr {s s₁ s₂ sp a w v k tr x} (ok : admitted sp a w = true) (fit : w.fits v)
      (h : D.write s sp a w v s₁) (rest : Run D s₁ k tr x s₂) :
      Run D s (.wr sp a w v k) (.wr sp a w v :: tr) x s₂

def Event.fits : Event → Prop
  | .rd _ _ w v | .wr _ _ w v => w.fits v

/-- Every observed value fits its access width. -/
theorem run_reads_fit {S} {D : DeviceSpec S} {α} {s p tr x s'} (h : Run D (α := α) s p tr x s') :
    ∀ e ∈ tr, e.fits := by
  induction h with
  | ret => simp
  | rd _ hr _ ih =>
    intro e he; simp at he
    rcases he with rfl | he
    · exact D.read_fits _ _ _ _ _ _ hr
    · exact ih e he
  | wr _ fit _ _ ih =>
    intro e he; simp at he
    rcases he with rfl | he
    · exact fit
    · exact ih e he

/-! ## Merging intrinsics is unsound -/

/-- A clear-on-read status register at MMIO address 0: reads return the latched
value and clear it. Writes latch the value. -/
def clearOnRead : DeviceSpec Nat where
  name := "example: clear-on-read 8-bit status register"
  read s sp a w v s' := sp = .mmio ∧ a = 0 ∧ w = .b8 ∧ v = s % 256 ∧ s' = 0
  write s sp a w v s' := sp = .mmio ∧ a = 0 ∧ w = .b8 ∧ s' = s + v
  read_fits := by
    rintro s sp a w v s' ⟨-, -, rfl, rfl, -⟩
    simp [Width.fits, Width.bytes]; omega

def readTwice : Prog (Nat × Nat) := .rd .mmio 0 .b8 fun x => .rd .mmio 0 .b8 fun y => .ret (x, y)
def readOnce : Prog (Nat × Nat) := .rd .mmio 0 .b8 fun x => .ret (x, x)

theorem no_read_merge :
    Run clearOnRead (5 : Nat) readTwice [.rd .mmio 0 .b8 5, .rd .mmio 0 .b8 0] (5, 0) (0 : Nat) ∧
    ∀ tr r s', Run clearOnRead (5 : Nat) readOnce tr r s' → r = (5, 5) := by
  refine ⟨.rd rfl ⟨rfl, rfl, rfl, rfl, rfl⟩ (.rd rfl ⟨rfl, rfl, rfl, rfl, rfl⟩ (.ret _ _)), ?_⟩
  intro tr r s' h
  cases h with
  | rd _ hr rest =>
    obtain ⟨-, -, -, rfl, -⟩ := hr
    cases rest; rfl

theorem no_write_merge :
    ∀ tr s', Run clearOnRead (0 : Nat) (.wr .mmio 0 .b8 1 (.wr .mmio 0 .b8 1 (.ret ()))) tr () s' →
      s' = (2 : Nat) := by
  intro tr s' h
  cases h with
  | wr _ _ h1 r1 =>
    obtain ⟨-, -, -, rfl⟩ := h1
    cases r1 with
    | wr _ _ h2 r2 => obtain ⟨-, -, -, rfl⟩ := h2; cases r2; rfl

/-! ## 16550 UART transmit (port I/O) -/

/-- COM1 base. THR is `base`, LSR is `base + 5`. -/
def base : Nat := 0x3F8

structure Uart where
  thre : Bool
  sent : List Nat

/-- Transcription of the PC16550D (SNLS378C) behaviour relevant to transmit:
an LSR read reports THRE in bit 5 (other bits unconstrained), and the
transmitter may empty the holding register at any time. A THR write while THRE
is set queues the byte and clears THRE. A THR write while THRE is clear, and
every other access, is left unconstrained. -/
def uart16550 : DeviceSpec Uart where
  name := "TI PC16550D, SNLS378C: LSR.THRE, THR"
  read s sp a w v s' :=
    w.fits v ∧
    if sp = .port ∧ a = base + 5 ∧ w = .b8 then
      v.testBit 5 = s.thre ∧ s'.sent = s.sent ∧ (s.thre = true → s'.thre = true)
    else True
  write s sp a w v s' :=
    if sp = .port ∧ a = base ∧ w = .b8 ∧ s.thre = true then
      s' = ⟨false, s.sent ++ [v]⟩
    else True
  read_fits := fun _ _ _ _ _ _ h => h.1

/-- Poll LSR at most `n` times, then write `c` to THR once THRE is seen. -/
def putc (c : Nat) : Nat → Prog Bool
  | 0 => .ret false
  | n + 1 => .rd .port (base + 5) .b8 fun lsr =>
      if lsr.testBit 5 then .wr .port base .b8 c (.ret true) else putc c n

/-- **Every allowed world:** success sends exactly `c`, timeout sends nothing. -/
theorem putc_spec (c n : Nat) {s s' : Uart} {tr ok}
    (h : Run uart16550 s (putc c n) tr ok s') :
    s'.sent = if ok then s.sent ++ [c] else s.sent := by
  induction n generalizing s s' tr ok with
  | zero => cases h; rfl
  | succ n ih =>
    cases h with
    | @rd _ s₁ _ _ _ _ v _ _ _ _ hr rest =>
      obtain ⟨-, hr⟩ := hr
      simp only [base, true_and, ite_true] at hr
      obtain ⟨hbit, hsent, hmono⟩ := hr
      by_cases hb : v.testBit 5 = true
      · simp only [hb, ite_true] at rest
        cases rest with
        | wr _ _ hw r2 =>
          cases r2
          have : s₁.thre = true := hmono (hbit ▸ hb)
          simp only [uart16550, base, this, and_self, ite_true] at hw
          subst hw; simp [hsent]
      · simp only [hb] at rest
        simpa [hsent] using ih rest

/-- Without the THRE check some allowed world loses the byte. -/
theorem blind_write_unsafe (c : Nat) (hc : c < 256) :
    Run uart16550 (⟨false, []⟩ : Uart) (.wr .port base .b8 c (.ret ())) [.wr .port base .b8 c] ()
      (⟨false, []⟩ : Uart) :=
  .wr rfl (by simp [Width.fits, Width.bytes]; omega) (by simp [uart16550]) (.ret _ _)

/-- 64-bit port I/O and misaligned MMIO have no run at all. -/
theorem rejected {S} {D : DeviceSpec S} {α} {s tr x s'} {k : Nat → Prog α} :
    ¬ Run D s (.rd .port 0x60 .b64 k) tr x s' ∧ ¬ Run D s (.rd .mmio 2 .b32 k) tr x s' := by
  constructor <;> intro h <;> cases h <;> simp_all [admitted, Width.bytes]

end FormLang.Experiments.X86PortMmio
