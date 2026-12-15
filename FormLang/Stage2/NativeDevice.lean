import FormLang.Stage2.NativeReport

/-! A sequential virt-device interface for the actual monitor's success arm.
The monitor does not poll the UART. A completed SB can therefore lose a byte,
and a completed SW can leave the machine running. Responses may depend on the
entire preceding store history. Acknowledgement means one byte delivered in
order, or completion of the success poweroff request, not just bus retirement.
Assume no other writers, reordering, DMA, later reset or spontaneous shutdown.
No delay bound, hardware fairness or claim about QEMU is implicit here. -/
namespace FormLang.Stage2.NativeDevice
open Backend.Rv64 NativeReport

structure Store where
  address : Nat
  width : Nat
  value : Nat

def tx (b : Nat) : Store := ⟨UART_PA, 1, b⟩
def test (w : Nat) : Store := ⟨TEST_PA, 4, w⟩

/-- Input history counts issued requests, including ignored ones. -/
abbrev Controller := List Store → Store → Bool

/-- Local hypotheses only on the two addresses and access widths used by the
success arm. Other addresses, the fault code and non-byte data are unconstrained. -/
structure Responsive (d : Controller) : Prop where
  accept : ∀ (history : List Nat) byte, byte < 256 → d (history.map tx) (tx byte) = true
  finish : ∀ history : List Nat, d (history.map tx) (test 0x5555) = true

structure Observation where
  serial : List UInt8
  shutdown : Bool

/-- Acknowledged byte writes transmit exactly one low byte. Ignored writes
produce no output. An acknowledged SW of the success code stops execution.
The only TEST operation in the traces considered here is the last event. -/
def consume (d : Controller) (history : List Store) : List Event → Observation
  | [] => ⟨[], false⟩
  | .uart b :: es =>
    let rest := consume d (history ++ [tx b]) es
    if d history (tx b) then { rest with serial := UInt8.ofNat b :: rest.serial } else rest
  | .test w :: es =>
    if w = 0x5555 ∧ d history (test w) then ⟨[], true⟩ else consume d (history ++ [test w]) es

/-- The received bytes must agree with the actual character numbers, not
merely their residues modulo 256. -/
def line (n : Nat) : List Nat :=
  ("\n[rv64] instret=" ++ toString n ++ "\n").toList.map Char.toNat

def Reported (d : Controller) (n : Nat) : Prop :=
  let obs := consume d [] (output n)
  obs.serial.map UInt8.toNat = line n ∧ obs.shutdown = true

private theorem trace (n : Nat) : output n = (line n).map Event.uart ++ [.test 0x5555] := by
  simp only [output, line, List.map_map, Function.comp_def]

/-- Width correctness comes from the SB rule, not from assuming that the
printed string is ASCII. -/
private theorem uart_bound {p s q t es} (run : NativeReport.Run p s q t es)
    {b} (mem : Event.uart b ∈ es) : b < 256 := by
  induction run with
  | refl | finish => simp at mem
  | trans _ _ first last => exact (List.mem_append.mp mem).elim first last
  | uart _ _ _ _ ih =>
    rcases List.mem_cons.mp mem with h | h
    · cases h; exact Nat.mod_lt _ (by decide)
    · exact ih h
  | _ => solve_by_elim

private theorem line_bound {p s q t n} (run : NativeReport.Run p s q t (output n)) :
    ∀ b ∈ line n, b < 256 := by
  intro b hb
  apply uart_bound run
  rw [trace]
  exact List.mem_append_left _ (List.mem_map.mpr ⟨_, hb, rfl⟩)

private theorem send {d : Controller} (accept : ∀ history byte, byte < 256 →
    d (List.map tx history) (tx byte) = true) (xs history : List Nat)
    (fit : ∀ b ∈ xs, b < 256) :
    (consume d (history.map tx) (xs.map Event.uart ++ [.test 0x5555])).serial.map UInt8.toNat = xs := by
  induction xs generalizing history with
  | nil => simp only [List.map_nil, List.nil_append, consume]; split <;> rfl
  | cons b bs ih =>
    rw [List.forall_mem_cons] at fit
    rw [List.map_cons, List.cons_append, consume, ite_eq_left (accept history b fit.1)]
    have tail := ih (history ++ [b]) fit.2
    rw [List.map_append, List.map_singleton] at tail
    simp only [List.map_cons, UInt8.toNat_ofNat', Nat.mod_eq_of_lt fit.1, tail]

/-- Shutdown and UART delivery are independent. In particular the test
store is issued even if every character was dropped. -/
private theorem final_test (d : Controller) (xs history : List Nat) :
    (consume d (history.map tx) (xs.map Event.uart ++ [.test 0x5555])).shutdown =
      d ((history ++ xs).map tx) (test 0x5555) := by
  induction xs generalizing history with
  | nil =>
    simp only [List.map_nil, List.nil_append, List.append_nil, consume]
    cases d (history.map tx) (test 0x5555) <;> simp
  | cons b bs ih =>
    rw [List.map_cons, List.cons_append, consume]
    have tail := ih (history ++ [b])
    rw [List.map_append, List.map_singleton, List.append_assoc, List.singleton_append] at tail
    split <;> exact tail

theorem shutdown (d : Controller) (n : Nat) :
    (consume d [] (output n)).shutdown = d ((line n).map tx) (test 0x5555) := by
  rw [trace]
  simpa only [List.map_nil, List.nil_append] using final_test d (line n) []

theorem reported {d : Controller} (ok : Responsive d) {p s q t n}
    (run : NativeReport.Run p s q t (output n)) : Reported d n := by
  refine ⟨?_, (shutdown d n).trans (ok.finish _)⟩
  rw [trace]
  exact send ok.accept _ [] (line_bound run)

/-- Non-vacuity: a controller accepting both recognized MMIO stores. -/
def ready : Controller := fun _ w =>
  (w.address == UART_PA && w.width == 1) ||
  (w.address == TEST_PA && w.width == 4 && w.value == 0x5555)

theorem responsive : Responsive ready := ⟨fun _ _ _ => rfl, fun _ => rfl⟩

/-- No response to the test device, but a functioning UART. -/
def uartOnly : Controller := fun _ w => w.address == UART_PA && w.width == 1

theorem spin_word : handler[199]? = some (jal 0 0) := by rw [NativeMonitor.handler_layout]; rfl

/-- Index 199 is a real JAL x0,0 in the loaded handler. Arbitrarily many
more instructions can retire without a single new MMIO write. -/
theorem spin (csr : Nat → Nat) (s : RSt) (k : Nat) :
    NativeMonitor.Steps handler csr 199 s 199 s k := by
  induction k with
  | zero => exact .refl
  | succ k ih =>
    exact .plain (i := .j 0) (pc' := 199) (by decide) spin_word rfl rfl ih

theorem unresponsive {p s t n} (run : NativeReport.Run p s 199 t (output n)) :
    (consume uartOnly [] (output n)).serial.map UInt8.toNat = line n ∧
    (consume uartOnly [] (output n)).shutdown = false ∧
    ∀ csr k, NativeMonitor.Steps handler csr 199 t 199 t k := by
  refine ⟨?_, ?_, fun csr k => spin csr t k⟩
  · rw [trace]
    exact send (d := uartOnly) (fun _ _ _ => rfl) _ [] (line_bound run)
  · rw [shutdown]; rfl

/-- Conversely, honoring the test request is not evidence of UART delivery. -/
def testOnly : Controller := fun _ w => w.address == TEST_PA && w.width == 4

theorem muted (n : Nat) : (consume testOnly [] (output n)).serial = [] ∧
    (consume testOnly [] (output n)).shutdown = true := by
  refine ⟨?_, (shutdown testOnly n).trans rfl⟩
  rw [trace]
  suffices ∀ (xs : List Nat) history,
      (consume testOnly history (xs.map Event.uart ++ [.test 0x5555])).serial = [] from this _ _
  intro xs history
  induction xs generalizing history with
  | nil => rfl
  | cons b bs ih => exact ih (history ++ [tx b])

end FormLang.Stage2.NativeDevice
