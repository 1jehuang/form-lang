import FormLang.Architecture.ServiceResidentAdmission
import FormLang.Architecture.ServiceResidentTrafficAck

/-! Publication is a word-memory projection, not execution of the controller.
Assume successful accesses, owner in RBP, encoded response in SIL and R8B,
and no intervening writes. Registers here exclude controller temporaries. -/
namespace FormLang.Architecture.ServiceResidentWitnessElf.Publish
open Backend.X64 Sys.KService Sys.KServiceSession Sys.KResident

/-- Additional source and exclusive-end operands for the loops checked by
`Traffic.linked`. Marker addresses refer to the first load segment. -/
structure Sources (u : Traffic.Reader) : Prop where
  receipt : u 0x849 4 = 0x11b408 ∧ u 0x880 4 = 0x11b410 ∧
    u 0x887 4 = 0x11b400 ∧ u 0x8c0 4 = 0x11b408
  fields : u 0x8e9 2 = 0xe889 ∧ u 0x919 2 = 0xf089 ∧ u 0x949 3 = 0xc08944
  account : u 0x950 7 = 0x04e1c148e98948 ∧ u 0x95a 4 = 0x11b800 ∧
    u 0x961 4 = 0x11b808 ∧ u 0x9d3 4 = 0x11b808 ∧ u 0x9da 4 = 0x11b810
  stop : u 0x98a 4 = 0x1007ce ∧ u 0xb75 4 = 0x1007d2 ∧
    u 0xb80 4 = 0x11b400 ∧ u 0xc05 4 = 0x11b408
  more : u 0xb27 4 = 0x1007d3 ∧ u 0xbbb 4 = 0x1007d7 ∧
    u 0xbc6 4 = 0x11b400 ∧ u 0xc2a 4 = 0x11b408

theorem linked : Traffic.Linked resident ∧ Sources (Traffic.read resident) := by
  refine ⟨Traffic.linked, ?_⟩
  unfold Traffic.read
  simp only [residentView.le]
  constructor <;> decide +kernel

def advance (x : XSt) : XSt := x.setM 0x11b400 ((x.m.mem 0x11b400 + 1) % 2^64)

theorem regs (x : XSt) : (advance x).r = x.r := rfl

theorem frame (x : XSt) (a : Nat) (ne : a ≠ 0x11b400) :
    (advance x).m.mem a = x.m.mem a := by simp [advance, X86.upd, ne]

theorem increment (x : XSt) :
    (advance x).m.mem 0x11b400 = (x.m.mem 0x11b400 + 1) % 2^64 := by
  simp [advance, X86.upd]

def ack (x : XSt) (i : Nat) : Bytes := ticket (x.m.mem 0x11b408) (x.m.mem 0x11b400) i

def record (x : XSt) (i : Nat) (r : Response) : Bytes :=
  let a := Admission.account Admission.bankLayout x i
  let (tag, value) := Sys.KServiceABI.encode r
  ack x i ++ [tag, value] ++ putLE 8 a.epoch ++ putLE 8 a.fuel

structure Post (e : Entry) (t : Bank) (x : XSt) (boot : Nat) : Prop where
  number : (advance x).m.mem 0x11b400 = e.number
  nonce : (advance x).m.mem 0x11b408 = boot
  regs : (advance x).r = x.r
  frame : ∀ a, a ≠ 0x11b400 → (advance x).m.mem a = x.m.mem a
  bank : Admission.Holds t (advance x)
  reply : record (advance x) e.frame.owner e.response = e.bytes boot
  ticket : ack (advance x) e.frame.owner = e.ack boot

variable {e : Entry} {t : Bank} {x : XSt} {n nonce : Nat}

theorem post (hi : e.frame.owner < 16) (balance : e.post = t e.frame.owner)
    (serial : e.number = n+1) (bound : e.number < 2^64) (held : Admission.Holds t x)
    (seq : x.m.mem 0x11b400 = n) (boot : x.m.mem 0x11b408 = nonce) : Post e t x nonce := by
  have number : (advance x).m.mem 0x11b400 = e.number := by
    rw [increment, seq, ← serial, Nat.mod_eq_of_lt bound]
  have stable := (frame x 0x11b408 (by decide)).trans boot
  have bank : Admission.Holds t (advance x) := held.transport fun a lo _ => frame x a (by omega)
  have echo : ack (advance x) e.frame.owner = e.ack nonce := by
    rw [ack, stable, number, Entry.ack]
  refine ⟨number, stable, regs x, frame x, bank, ?_, echo⟩
  simp only [record, echo, bank _ hi, Entry.bytes, balance]

theorem Post.ack_match (p : Post e t x nonce) (rest : Bytes) (more : Bool) :
    Traffic.ackTarget nonce e (ack (advance x) e.frame.owner ++ rest) more =
      if more then 0x541 else 0xb05 := by rw [p.ticket, Traffic.ack_match]

theorem Post.ack_refused (p : Post e t x nonce) (wire : Bytes) (more : Bool) :
    Traffic.ackTarget nonce e wire more = 0x77c ↔
      ∀ rest, wire ≠ ack (advance x) e.frame.owner ++ rest := by
  rw [p.ticket, Traffic.ack_refused]

/-- Marker bytes from the linked read-only segment, followed by the current
sequence word even when the turn had no publications. -/
def nextBytes (x : XSt) : Bytes :=
  (resident.extract 0x17d3 0x17d7).toList ++ putLE 8 (x.m.mem 0x11b400)

def doneBytes (x : XSt) : Bytes :=
  (resident.extract 0x17ce 0x17d2).toList ++ putLE 8 (x.m.mem 0x11b400)

theorem markers (seq : x.m.mem 0x11b400 = n) :
    nextBytes x = "NEXT".toUTF8.toList ++ putLE 8 n ∧ doneBytes x = done n := by
  have pins := Traffic.resident_pins
  simp only [Traffic.pins, Bool.and_eq_true] at pins
  rw [nextBytes, doneBytes, seq, eq_of_beq pins.2, eq_of_beq pins.1.2, done]
  exact ⟨rfl, rfl⟩

end FormLang.Architecture.ServiceResidentWitnessElf.Publish
