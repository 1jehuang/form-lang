import FormLang.Sys.KServiceMailbox

/-! Canonical byte image of one mailbox slot. A write replaces the entire
image, including unused payload bytes. This specifies values, not atomicity
or the physical mechanism for performing a write. -/
namespace FormLang.Sys.KServiceSlotLayout
open KServiceMailbox

def tag : Slot → UInt8
  | .empty => 0
  | .pending (.packet ..) => 1
  | .pending .overflow => 2
  | .ready _ => 3

def payload : Slot → List UInt8
  | .empty => []
  | .pending x => x.bytes
  | .ready (a,b) => [a,b]

theorem bounded (s : Slot) : (payload s).length ≤ 268 := by
  match s with
  | .empty | .pending .overflow => exact Nat.zero_le _
  | .pending (.packet _ h) => exact h
  | .ready (_,_) => change 2 ≤ 268; decide

/-- Tag, little-endian length, then 268 bytes including zero padding. -/
def encode (s : Slot) : List UInt8 :=
  let bs := payload s
  tag s :: UInt8.ofNat bs.length :: UInt8.ofNat (bs.length / 256) ::
    (bs ++ List.replicate (268 - bs.length) 0)

@[simp] theorem encode_length (s : Slot) : (encode s).length = 271 := by
  have := bounded s
  simp only [encode, List.length_cons, List.length_append, List.length_replicate]
  omega

theorem zero_slack (s : Slot) :
    (encode s).drop (3 + (payload s).length) = List.replicate (268 - (payload s).length) 0 := by
  rw [Nat.add_comm]
  simp [encode]

theorem put_zero_slack (d : Device) (i : Bool) (s : Slot) :
    (encode (slot (put d i s) i)).drop (3 + (payload s).length) =
      List.replicate (268 - (payload s).length) 0 := by
  rw [written, zero_slack]

private def candidate : List UInt8 → Option Slot
  | t :: lo :: hi :: body =>
    let bs := body.take (lo.toNat + 256 * hi.toNat)
    match t.toNat with
    | 0 => some .empty
    | 1 => if h : bs.length ≤ 268 then some (.pending (.packet bs h)) else none
    | 2 => some (.pending .overflow)
    | 3 => match body with
      | a :: b :: _ => some (.ready (a,b))
      | _ => none
    | _ => none
  | _ => none

private theorem length_le16 (n : Nat) (h : n ≤ 268) :
    n % 256 + 256 * (n / 256 % 256) = n := by
  omega

private theorem candidate_encode (s : Slot) : candidate (encode s) = some s := by
  match s with
  | .empty | .pending .overflow | .ready (_,_) => rfl
  | .pending (.packet bs h) =>
    simp [encode, tag, payload, KServiceABI.Input.bytes, candidate, length_le16 _ h, h]

/-- Reject all noncanonical images, including nonzero padding. -/
def decode (bytes : List UInt8) : Option Slot := do
  let s ← candidate bytes
  if encode s = bytes then some s else none

@[simp] theorem roundtrip (s : Slot) : decode (encode s) = some s := by
  simp [decode, candidate_encode]

theorem canonical {bytes s} : decode bytes = some s ↔ encode s = bytes := by
  constructor
  · unfold decode
    cases candidate bytes with
    | none => simp
    | some v =>
      simp only [bind, Option.bind]
      split
      · intro h; cases h; assumption
      · simp
  · rintro rfl; exact roundtrip _

theorem injective {s t : Slot} (h : encode s = encode t) : s = t := by
  simpa using congrArg decode h

end FormLang.Sys.KServiceSlotLayout
