import FormLang.Sys.KServiceABI

/-!
Single-channel stop-and-wait framing, outside the service wire format.
The sender waits for one reply before sending the next request. The channel
is fixed externally. `receive` models one attempt on a buffered byte stream:
`none` means retain the original buffer and wait for more, `.packet` allows
continuation on the suffix after replying, and `.overflow` is terminal.
Never interpret the suffix of an overflow as another header. These are pure
prefix bounds, not claims about physical UART reads, delivery or timing.
-/
namespace FormLang.Sys.KServiceFraming
open KServiceABI

/-- Outer little-endian u16 length followed by the entire ABI packet. -/
def frame (bytes : List UInt8) (_ : bytes.length ≤ 268) : List UInt8 :=
  UInt8.ofNat bytes.length :: UInt8.ofNat (bytes.length / 256) :: bytes

def size (lo hi : UInt8) : Nat := lo.toNat + 256 * hi.toNat

/-- Return the ABI input and unread suffix. Only measure the bounded prefix. -/
def receive : List UInt8 → Option (Input × List UInt8)
  | lo :: hi :: rest =>
    if h : size lo hi ≤ 268 then
      let body := rest.take (size lo hi)
      if full : body.length = size lo hi then
        some (.packet body (full ▸ h), rest.drop (size lo hi))
      else none
    else some (.overflow, rest)
  | _ => none

/-- After the reply, only a packet permits another receive. -/
def resume : Input × List UInt8 → Option (List UInt8)
  | (.packet _ _, suffix) => some suffix
  | (.overflow, _) => none

theorem oversized (lo hi : UInt8) (rest : List UInt8) (bad : 268 < size lo hi) :
    receive (lo :: hi :: rest) = some (.overflow, rest) := by
  simp [receive, Nat.not_le.mpr bad]

theorem terminal (lo hi : UInt8) (rest : List UInt8) (bad : 268 < size lo hi) :
    (receive (lo :: hi :: rest)).bind resume = none := by
  rw [oversized lo hi rest bad]
  rfl

theorem incomplete (lo hi : UInt8) (rest : List UInt8) (h : size lo hi ≤ 268)
    (short : rest.length < size lo hi) : receive (lo :: hi :: rest) = none := by
  simp [receive, h, Nat.min_eq_right (Nat.le_of_lt short), Nat.ne_of_lt short]

theorem roundtrip (bytes suffix : List UInt8) (h : bytes.length ≤ 268) :
    receive (frame bytes h ++ suffix) = some (.packet bytes h, suffix) := by
  have len : size (UInt8.ofNat bytes.length) (UInt8.ofNat (bytes.length / 256)) =
      bytes.length := by
    simp only [size, UInt8.toNat_ofNat']
    omega
  simp [frame, receive, len, h]

theorem consumed {stream suffix : List UInt8} {input : Input}
    (ok : receive stream = some (input, suffix)) :
    stream.length = 2 + input.bytes.length + suffix.length ∧
    stream.length ≤ 270 + suffix.length := by
  unfold receive at ok
  split at ok
  · simp only at ok
    split at ok
    · split at ok
      · cases ok
        simp only [List.length_cons, Input.bytes, List.length_take, List.length_drop]
        omega
      · contradiction
    · cases ok
      simp [Input.bytes] <;> omega
  · contradiction

end FormLang.Sys.KServiceFraming
