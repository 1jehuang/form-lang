import FormLang.Sys.KServiceWordImage
import FormLang.Sys.KServiceSlotLayout

/-! Canonical retained prefix of the native pilot. Excludes alignment padding
and the transient execution arena. A byte image describes a serialized event
boundary. It is not permission to accept snapshots from an untrusted peer. -/
namespace FormLang.Sys.KServiceDeviceImage
open KServiceMailbox

def encode (d : Device) : List UInt8 :=
  KServiceWordImage.encode d.words ++
    (KServiceSlotLayout.encode d.a ++ KServiceSlotLayout.encode d.b)

@[simp] theorem encode_length (d) : (encode d).length = 606 := by simp [encode]

def decode (bs : List UInt8) : Option Device := do
  let w ← KServiceWordImage.decode (bs.take 64)
  let a ← KServiceSlotLayout.decode ((bs.drop 64).take 271)
  let b ← KServiceSlotLayout.decode (bs.drop 335)
  return ⟨w,a,b⟩

private theorem parts (d : Device) :
    (encode d).take 64 = KServiceWordImage.encode d.words ∧
    ((encode d).drop 64).take 271 = KServiceSlotLayout.encode d.a ∧
    (encode d).drop 335 = KServiceSlotLayout.encode d.b := by
  have left (xs ys : List UInt8) {n} (len : xs.length = n) :
      (xs ++ ys).take n = xs ∧ (xs ++ ys).drop n = ys := by subst n; simp
  obtain ⟨a,b⟩ := left _ (KServiceSlotLayout.encode d.a ++ KServiceSlotLayout.encode d.b)
    (KServiceWordImage.encode_length d.words)
  obtain ⟨c,e⟩ := left _ (KServiceSlotLayout.encode d.b) (KServiceSlotLayout.encode_length d.a)
  refine ⟨a,by rw [encode,b,c],?_⟩
  rw [show 335 = 64 + 271 from rfl, ← List.drop_drop, encode, b, e]

@[simp] theorem roundtrip (d : Device) : decode (encode d) = some d := by
  obtain ⟨a,b,c⟩ := parts d
  simp [decode,a,b,c]

theorem canonical {bs d} : decode bs = some d ↔ encode d = bs := by
  constructor
  · unfold decode
    cases hw : KServiceWordImage.decode (bs.take 64)
    · simp
    cases ha : KServiceSlotLayout.decode ((bs.drop 64).take 271)
    · simp
    cases hb : KServiceSlotLayout.decode (bs.drop 335)
    · simp
    intro h
    cases h
    simp only [encode, KServiceWordImage.canonical.mp hw,
      KServiceSlotLayout.canonical.mp ha, KServiceSlotLayout.canonical.mp hb]
    rw [show 335 = 64 + 271 from rfl, ← List.drop_drop, List.take_append_drop,
      List.take_append_drop]
  · rintro rfl; exact roundtrip _

/-- A malformed state stops the transition. No default state or counter reset. -/
def step (bs : Option (List UInt8)) (e : Event) := do
  let image ← bs
  let d ← decode image
  return encode (act d e)

theorem history (d : Device) (es : List Event) :
    es.foldl step (some (encode d)) = some (encode (es.foldl act d)) := by
  induction es generalizing d with
  | nil => rfl
  | cons e es ih =>
    have one : step (some (encode d)) e = some (encode (act d e)) := by simp [step]
    rw [List.foldl_cons, one, List.foldl_cons, ih]

theorem fail_stop {bs} (bad : decode bs = none) (e : Event) (es : List Event) :
    (e :: es).foldl step (some bs) = none := by
  have one : step (some bs) e = none := by simp [step,bad]
  rw [List.foldl_cons, one]
  induction es with
  | nil => rfl
  | cons _ _ ih => exact ih

end FormLang.Sys.KServiceDeviceImage
