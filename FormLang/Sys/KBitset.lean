import FormLang.Backend.X64PairedService

/-!
# Cardinality of a tenant's bounded bit vector

One bit per guest word, a zero bit is a NOP and a one bit increments the
accumulator. The strict size bound prevents modular wraparound, even for
an all-ones vector. The host expands the bits but never supplies a count.
-/
namespace FormLang.Sys.KBitset
open KService KInvoke Backend.X64

def encode (bits : List Bool) : List UInt8 := bits.map fun b => if b then 1 else 0

def request (owner epoch : Nat) (bits : List Bool) : Request :=
  { owner, epoch, input := 0, code := encode bits }

theorem count_span (bits : List Bool) (m : Nat → Nat) (a p : Nat)
    (fits : a + bits.length < 256)
    (data : ∀ i, i < bits.length → m (p+i) = loadCode (encode bits) i) :
    KGuest.interpret m a p bits.length bits.length = some (a + bits.count true) := by
  induction bits generalizing p a with
  | nil => simp [KGuest.interpret]
  | cons bit bits ih =>
    have hd := data 0 (by simp)
    have tl (i : Nat) (hi : i < bits.length) : m (p+1+i) = loadCode (encode bits) i := by
      have eq := data (i+1) (by simp [hi])
      rw [show p+1+i = p+(i+1) by omega]
      simpa [loadCode,encode] using eq
    simp only [List.length_cons] at fits ⊢
    rw [Nat.add_zero] at hd
    rw [KGuest.interpret, hd]
    cases bit with
    | false =>
      simpa [encode,loadCode,KGuest.step] using ih a (p+1) (by omega) tl
    | true =>
      simpa [encode,loadCode,KGuest.step,Nat.mod_eq_of_lt (show a+1 < 256 by omega),
        Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (a+1) (p+1) (by omega) tl

theorem exact_count (bits : List Bool) (fits : bits.length < 256) :
    engine 0 (encode bits) = some (UInt8.ofNat (bits.count true)) := by
  have h := count_span bits (loadCode (encode bits)) 0 0 (by simpa using fits) (by simp)
  rw [engine,show (encode bits).length = bits.length by simp [encode]]
  simpa using congrArg (Option.map UInt8.ofNat) h

theorem returned {b t owner epoch bits x y n}
    (h : PairedService.Input b t (request owner epoch bits)) (fits : bits.length < 256)
    (path : XSteps Invoke.program 0 (PairedService.project b t x) Service.stop y n) :
    Service.reply (PairedService.project b t x) y = .result (UInt8.ofNat (bits.count true)) ∧
    n + 1 ≤ 95 * bits.length + 76 := by
  have post := Service.every_return (PairedService.start_ok h x 0) path
  constructor
  · rw [post.response]; simp [request,exact_count bits fits]
  · simpa [request,encode] using post.bound

end FormLang.Sys.KBitset
