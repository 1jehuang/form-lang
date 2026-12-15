import FormLang.Sys.KReadyProgressOrder
import FormLang.Sys.KServiceFraming

/-!
# Resident service serial transcript

`oracle` consumes a complete capture of the host-to-service direction and
predicts the exact service-to-host direction. The host supplies the enabled
accounts once, and supplies packets in increasing owner order each round.
Delivery and mandatory acknowledgements instead follow the ready cursor.
This is a byte-stream model, not a claim about I/O timing or authentication.
-/
namespace FormLang.Sys.KResident
open KService KServiceSession KReady.Progress

abbrev Bytes := List UInt8
abbrev Store := List (Nat × Account)

def putLE : Nat → Nat → Bytes
  | 0, _ => []
  | w+1, n => UInt8.ofNat n :: putLE w (n / 256)

def getLE : Nat → Bytes → Option (Nat × Bytes)
  | 0, bs => some (0, bs)
  | _+1, [] => none
  | w+1, b::bs => (getLE w bs).map fun (n, rest) => (b.toNat + 256*n, rest)

def consume : Bytes → Bytes → Option Bytes
  | [], bs => some bs
  | _::_, [] => none
  | a::as, b::bs => if a = b then consume as bs else none

def owners (mask : Nat) := (List.range 16).filter fun i => maskFlag mask i != 0

def readFields (read : Bytes → Option (α × Bytes)) :
    List Nat → Bytes → Option (List (Nat × α) × Bytes)
  | [], bs => some ([], bs)
  | i::is, bs => do
    let (x, bs) ← read bs
    let (xs, bs) ← readFields read is bs
    return ((i,x)::xs, bs)

def readAccount (bs : Bytes) : Option (Account × Bytes) := do
  let (epoch, bs) ← getLE 8 bs
  let (fuel, bs) ← getLE 8 bs
  return (⟨epoch, fuel⟩, bs)

structure Header where
  nonce : Nat
  enabled : Nat
  accounts : Store

def readHeader (bs : Bytes) : Option (Header × Bytes) := do
  let (nonce, bs) ← getLE 8 bs
  let (enabled, bs) ← getLE 2 bs
  if nonce = 0 ∨ enabled = 0 then none else
    let (accounts, bs) ← readFields readAccount (owners enabled) bs
    return (⟨nonce, enabled, accounts⟩, bs)

structure State where
  cursor : Nat
  count : Nat
  accounts : Store

def Header.start (h : Header) : State := ⟨15, 0, h.accounts⟩

structure Batch where
  mask : Nat
  packets : List (Nat × Bytes)

def Batch.order (b : Batch) (s : State) := maskOrder s.cursor b.mask

def Batch.frames (b : Batch) (s : State) : List Frame :=
  (b.order s).map fun i => ⟨i, (b.packets.lookup i).getD []⟩

/-- Reject an incomplete or oversized *outer* frame. Empty and malformed
inner packets still get a service response and consume a sequence number. -/
def readPacket (bs : Bytes) : Option (Bytes × Bytes) :=
  match KServiceFraming.receive bs with
  | some (.packet body _, rest) => some (body, rest)
  | _ => none

def readBatch (h : Header) (s : State) (bs : Bytes) : Option (Batch × Bytes) := do
  let (mask, bs) ← getLE 2 bs
  if mask = 0 ∨ mask &&& h.enabled ≠ mask then none else
    let (packets, bs) ← readFields readPacket (owners mask) bs
    let b : Batch := ⟨mask, packets⟩
    if s.count + (b.order s).length < 2^64 then some (b, bs) else none

def bank (accounts : Store) : Bank := fun i => (accounts.lookup i).getD ⟨0, 0⟩

/-- Replace the owner's slot instead of retaining a chain of bank closures. -/
def store (i : Nat) (a : Account) : Store → Store
  | [] => [(i,a)]
  | (j,b)::xs => if i = j then (i,a)::xs else (j,b)::store i a xs

def serve (xs : Store) (f : Frame) : Response × Store :=
  match f.decode with
  | none => (.rejected, xs)
  | some q =>
    let out := dispatch KInvoke.engine (bank xs q.owner) q
    (out.1, store q.owner out.2 xs)

structure Entry where
  frame : Frame
  number : Nat
  response : Response
  post : Account

def deliver (n : Nat) (xs : Store) : List Frame → List Entry × Store
  | [] => ([], xs)
  | f::fs =>
    let (r, ys) := serve xs f
    let (es, zs) := deliver (n+1) ys fs
    (⟨f, n+1, r, bank ys f.owner⟩::es, zs)

structure Turn where
  entries : List Entry
  after : State

def play (s : State) (b : Batch) : Turn :=
  let (es, xs) := deliver s.count s.accounts (b.frames s)
  ⟨es, (b.order s).getLastD s.cursor, s.count + (b.order s).length, xs⟩

theorem deliver_frames (n : Nat) (xs : Store) (fs : List Frame) :
    (deliver n xs fs).1.map Entry.frame = fs := by
  induction fs generalizing n xs <;> simp [deliver, *]

theorem play_frames (s : State) (b : Batch) :
    (play s b).entries.map Entry.frame = b.frames s :=
  deliver_frames s.count s.accounts (b.frames s)

def Header.ready (h : Header) : Bytes := "FORM16\nREADY".toUTF8.toList ++ putLE 8 h.nonce

def ticket (nonce number owner : Nat) : Bytes :=
  putLE 8 nonce ++ putLE 8 number ++ [UInt8.ofNat owner]

def Entry.ack (nonce : Nat) (e : Entry) := ticket nonce e.number e.frame.owner

def Entry.bytes (nonce : Nat) (e : Entry) : Bytes :=
  let (tag, value) := KServiceABI.encode e.response
  e.ack nonce ++ [tag, value] ++ putLE 8 e.post.epoch ++ putLE 8 e.post.fuel

def Turn.acks (nonce : Nat) (t : Turn) := t.entries.flatMap (Entry.ack nonce)

def Turn.bytes (nonce : Nat) (t : Turn) :=
  t.entries.flatMap (Entry.bytes nonce) ++ "NEXT".toUTF8.toList ++ putLE 8 t.after.count

def done (n : Nat) := "DONE".toUTF8.toList ++ putLE 8 n

def readTurn (h : Header) (s : State) (bs : Bytes) : Option (Turn × Bytes) := do
  let (b, bs) ← readBatch h s bs
  let t := play s b
  let rest ← consume (t.acks h.nonce) bs
  return (t, rest)

/-- Only a final zero mask at EOF stops the stream. Each round consumes at
least two bytes. Use one initial length bound and a reverse output accumulator
so long captures need neither repeated suffix lengths nor growing appends. -/
def loop (h : Header) : Nat → State → Bytes → Bytes → Option Bytes
  | 0, _, _, _ => none
  | k+1, s, bs, rev =>
    if bs = [0,0] then some (rev.reverse ++ done s.count) else
      match readTurn h s bs with
      | none => none
      | some (t, rest) => loop h k t.after rest ((t.bytes h.nonce).reverse ++ rev)

def oracle (input : Bytes) : Option Bytes := do
  let (h, bs) ← readHeader input
  loop h bs.length h.start bs h.ready.reverse

end FormLang.Sys.KResident
