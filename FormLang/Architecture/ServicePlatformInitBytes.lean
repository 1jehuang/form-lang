import FormLang.Architecture.ServicePlatformInitInput

/-! Physical data-memory observations at startup, not instruction retirement. -/
namespace FormLang.Architecture.ServicePlatformInitBytes
open Backend.X64 BootByteWalk

def byte (t : XSt) (v : Nat) : UInt8 :=
  ((t.m.mem (v - v % 8) / 256^(v%8)) % 256).toUInt8

private theorem digit (ram : Bytes) (p n j : Nat) (lt : j < n) :
    readLE ram p n / 256^j % 256 = (ram (p+j)).toNat := by
  induction j generalizing p n with
  | zero =>
    cases n with
    | zero => contradiction
    | succ n =>
      rw [readLE, Nat.pow_zero, Nat.div_one, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (ram p).toNat_lt, Nat.add_zero]
  | succ j ih =>
    cases n with
    | zero => contradiction
    | succ n =>
      rw [readLE, Nat.pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by decide),
        Nat.div_eq_of_lt (ram p).toNat_lt, Nat.zero_add, ih _ _ (by omega),
        show p + 1 + j = p + j.succ by omega]

private theorem readback (ram : Bytes) (t : XSt) (v : Nat)
    (eq : t.m.mem (v - v % 8) = word ram (v - v % 8)) : byte t v = ram v := by
  rw [byte, eq, word, digit ram _ _ _ (Nat.mod_lt _ (by decide)),
    show v - v % 8 + v % 8 = v by omega]
  exact UInt8.ofNat_toNat

/-- Reading back an aligned word through its bytes preserves the word. -/
theorem word_eq {ram : Bytes} {t : XSt} {p : Nat} (ha : p % 8 = 0)
    (eq : t.m.mem p = word ram p) : word (byte t) p = word ram p := by
  have interval (v n : Nat) (lo : p ≤ v) (hi : v + n ≤ p + 8) :
      readLE (byte t) v n = readLE ram v n := by
    induction n generalizing v with
    | zero => rfl
    | succ n ih =>
      have base : v - v % 8 = p := by omega
      rw [readLE, readLE, readback ram t v (by rw [base]; exact eq),
        ih (v + 1) (by omega) (by omega)]
  exact interval p 8 (Nat.le_refl _) (Nat.le_refl _)

/-- Both code spans and serial data after the two mutable reservation words. -/
theorem loaded {initial ram : Bytes} {t : XSt} (h : ServicePlatform.Handoff initial ram)
    (f : ServicePlatformInitABI.Frame (ServicePlatformInitInput.input ram) t) (a : Nat)
    (r : (0x1000 ≤ a ∧ a < 0x1db4) ∨ (0x18000 ≤ a ∧ a < 0x18c39) ∨
      (0x2010 ≤ a ∧ a < 0x206b)) :
    byte t (0xff000 + a) = ram (0xff000 + a) ∧
    ram (0xff000 + a) = Backend.X64ShippedAccept.staged[a]?.getD 0 := by
  constructor
  · let p := 0xff000 + a - (0xff000 + a) % 8
    refine readback ram t _ ((f p ?_).trans ?_)
    · unfold ServicePlatformInitABI.Keep p
      omega
    refine ((ServicePlatformInitWarm.ready h).frame p (by unfold p; omega)).trans ?_
    have eq : (ServicePlatformCall.after ram).m.mem p =
        if p = 0x10cf48 then 0x10011b else word ram p := congrFun (ServicePlatformCall.issued h).mem p
    exact eq.trans (ite_eq_right (show p ≠ 0x10cf48 by unfold p; omega))
  · have eq := ServicePlatformSnapshot.loaded h a (by unfold ServicePlatformSnapshot.Window; omega)
    rw [ServicePlatformSnapshot.physical, ite_eq_left (show a < 0x19000 by omega)] at eq
    exact eq

end FormLang.Architecture.ServicePlatformInitBytes
