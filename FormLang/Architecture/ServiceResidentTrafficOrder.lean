import FormLang.Architecture.ServiceResidentTrafficBytes

/-!
# Order of resident data-port operations

Interleave the existing byte streams as in `scripts/kernel/controller.c`:
FORM16 first, then the account table, READY and nonce, then one request
batch at a time. Replies alternate with complete ticket echoes. Only the
low mask byte (also for the stop marker) can idle. The projection proof
relates this order to both streams, not a compiler certification of C.
-/
namespace FormLang.Architecture.ServiceResidentWitnessElf.Traffic
open Sys.KResident

inductive Op where
  | idle (byte : UInt8)
  | rx (byte : UInt8)
  | tx (byte : UInt8)

def Op.transmit : Op → Bool
  | .tx _ => true
  | _ => false

def Op.waits : Op → Bool
  | .idle _ => true
  | _ => false

def Op.byte : Op → UInt8
  | .idle b | .rx b | .tx b => b

def stream (tx : Bool) (ops : List Op) : Bytes :=
  (ops.filter fun op => op.transmit == tx).map Op.byte

def idles (ops : List Op) := (ops.filter Op.waits).length

def receive (bs : Bytes) := bs.map Op.rx
def send (bs : Bytes) := bs.map Op.tx

def startup (h : Header) := send "FORM16\n".toUTF8.toList ++ receive h.bytes ++
  send ("READY".toUTF8.toList ++ putLE 8 h.nonce)

def intake (b : Batch) := Op.idle (UInt8.ofNat b.mask) :: receive b.bytes.tail

def exchange (nonce : Nat) (es : List Entry) :=
  es.flatMap fun e => send (e.bytes nonce) ++ receive (e.ack nonce)

def advance (n : Nat) := send ("NEXT".toUTF8.toList ++ putLE 8 n)

def turn (h : Header) (s : State) (b : Batch) :=
  let t := play s b
  intake b ++ exchange h.nonce t.entries ++ advance t.after.count

def rounds (h : Header) : State → List Batch → List Op
  | s, [] => .idle 0 :: .rx 0 :: send (done s.count)
  | s, b::bs => turn h s b ++ rounds h (play s b).after bs

def schedule (h : Header) (bs : List Batch) := startup h ++ rounds h h.start bs

theorem stream_append (tx : Bool) (a b : List Op) :
    stream tx (a ++ b) = stream tx a ++ stream tx b := by simp [stream]

theorem idles_append (a b : List Op) : idles (a ++ b) = idles a + idles b := by simp [idles]

theorem length (ops : List Op) :
    ops.length = (stream false ops).length + (stream true ops).length := by
  induction ops with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp [stream, Op.transmit] at ih ⊢ <;> omega

theorem receive_stream (tx : Bool) (bs : Bytes) :
    stream tx (receive bs) = if tx then [] else bs := by
  cases tx <;> simp [stream, receive, Op.transmit, Op.byte, List.filter_map, Function.comp_def]

theorem send_stream (tx : Bool) (bs : Bytes) :
    stream tx (send bs) = if tx then bs else [] := by
  cases tx <;> simp [stream, send, Op.transmit, Op.byte, List.filter_map, Function.comp_def]

theorem receive_fixed (bs : Bytes) : idles (receive bs) = 0 := by
  simp [idles, receive, List.filter_map, Op.waits, Function.comp_def]

theorem send_fixed (bs : Bytes) : idles (send bs) = 0 := by
  simp [idles, send, List.filter_map, Op.waits, Function.comp_def]

theorem intake_exact (b : Batch) : stream false (intake b) = b.bytes ∧
    stream true (intake b) = [] ∧ idles (intake b) = 1 := by
  change stream false ([.idle (UInt8.ofNat b.mask)] ++ receive b.bytes.tail) = _ ∧
    stream true ([.idle (UInt8.ofNat b.mask)] ++ receive b.bytes.tail) = _ ∧
    idles ([.idle (UInt8.ofNat b.mask)] ++ receive b.bytes.tail) = _
  simp only [stream_append, receive_stream, idles_append, receive_fixed]
  exact ⟨rfl,rfl,rfl⟩

theorem exchange_exact (nonce : Nat) (es : List Entry) :
    stream false (exchange nonce es) = es.flatMap (Entry.ack nonce) ∧
    stream true (exchange nonce es) = es.flatMap (Entry.bytes nonce) ∧
    idles (exchange nonce es) = 0 := by
  induction es with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons e es ih =>
    simp [exchange, stream_append, send_stream, receive_stream, idles_append, receive_fixed,
      send_fixed] at ih ⊢
    exact ih

theorem turn_exact (h : Header) (s : State) (b : Batch) :
    stream false (turn h s b) = received h s b ∧ stream true (turn h s b) = sent h s b ∧
    idles (turn h s b) = 1 := by
  obtain ⟨a, b', c⟩ := intake_exact b
  obtain ⟨r, t, u⟩ := exchange_exact h.nonce (play s b).entries
  simp [turn, advance, stream_append, a, b', c, r, t, u, send_stream, idles_append, send_fixed,
    received, sent, Turn.acks, Turn.bytes]

theorem turn_cost {h s b} (ok : Batch.Valid h s b) :
    (turn h s b).length = batchCost b ∧ idles (turn h s b) = 1 := by
  obtain ⟨rx,tx,wait⟩ := turn_exact h s b
  rw [length, rx, tx]
  exact ⟨(batch_exact ok).both, wait⟩

private theorem dialogue_ops {h s bs out rs es u} (d : Dialogue h s bs out rs es u) :
    stream false (rounds h s rs) = bs ∧ stream true (rounds h s rs) = out ∧
    idles (rounds h s rs) = rs.length + 1 := by
  induction d with
  | stop s =>
    have eq : rounds h s [] = [.idle 0, .rx 0] ++ send (done s.count) := rfl
    simp only [eq, stream_append, send_stream, idles_append, send_fixed]
    exact ⟨rfl,rfl,rfl⟩
  | @turn s b bs out rs es u _ _ ih =>
    obtain ⟨rx,tx,wait⟩ := turn_exact h s b
    simp [rounds, stream_append, idles_append, rx, tx, wait, ih.1, ih.2.1, ih.2.2,
      received, sent, Nat.add_comm]

/-- Both projections agree, not just their lengths. There are exactly as
many potentially unbounded polls as batches plus the final stop mask. -/
structure Ordered (ops : List Op) (input output : Bytes) (n : Nat) : Prop where
  rx : stream false ops = input
  tx : stream true ops = output
  data : ops.length = input.length + output.length
  idle : idles ops = n+1

theorem ordered {input output h rs es u} (run : Session input output h rs es u) :
    Ordered (schedule h rs) input output rs.length := by
  cases run with
  | run _ d =>
    obtain ⟨rx,tx,wait⟩ := dialogue_ops d
    have markers : "FORM16\nREADY".toUTF8.toList =
        "FORM16\n".toUTF8.toList ++ "READY".toUTF8.toList := by decide +kernel
    rw [Header.ready, markers]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [schedule, startup, stream_append, send_stream, receive_stream, rx]
    · simp [schedule, startup, stream_append, send_stream, receive_stream, tx]
    · rw [length]
      simp [schedule, startup, stream_append, send_stream, receive_stream, rx, tx]
    · simp [schedule, startup, idles_append, receive_fixed, send_fixed, wait]

#print axioms turn_cost
#print axioms ordered

end FormLang.Architecture.ServiceResidentWitnessElf.Traffic
