import FormLang.Architecture.ServicePlatformYieldRun

namespace FormLang.Architecture.ServicePlatformYieldStore
open Backend.X64
open BootByteWalk (Bytes word readLE)
open ServicePlatformFirstWrites (put)

/-- The word machine's CALL agrees at every aligned address with the byte push. -/
theorem issued_at (i : Bool) {x : XSt} {m : Bytes} (r : BootCallSite.Ready x i true)
    (mem : x.m.mem = word m) (a : Nat) (align : a%8 = 0) :
    (BootCallSite.issue BootCallSite.service x).m.mem a = word (put m (BootWrapped.stack i) 0x100326) a := by
  have eq : (BootCallSite.issue BootCallSite.service x).m.mem a =
      if a = (BootWrapped.stack i) then 0x100326 else x.m.mem a :=
    congrFun (BootCallSite.issued r).2.2.2.1 a
  rw [eq, mem]
  by_cases hit : a = (BootWrapped.stack i)
  · subst a
    rw [ite_eq_left rfl, ServicePlatformFirstWrites.readback]
  rw [ite_eq_right hit]
  have sp : BootWrapped.stack i % 8 = 0 := by cases i <;> rfl
  have interval (v n : Nat) (lo : a ≤ v) (hi : v+n ≤ a+8) :
      readLE m v n = readLE (put m (BootWrapped.stack i) 0x100326) v n := by
    induction n generalizing v with
    | zero => simp only [readLE]
    | succ n ih =>
      rw [readLE, readLE, ServicePlatformFirstWrites.off m (BootWrapped.stack i) 0x100326 v (by omega),
        ih (v+1) (by omega) (by omega)]
  exact interval a 8 (Nat.le_refl _) (Nat.le_refl _)

theorem issued {x : XSt} {m : Bytes} (r : BootCallSite.Ready x false true)
    (mem : x.m.mem = word m) (a : Nat) (align : a%8 = 0) :
    (BootCallSite.issue BootCallSite.service x).m.mem a = word (put m 0x10cf48 0x100326) a :=
  issued_at false r mem a align

theorem read {z : XSt} {p : Nat} (al : p%8 = 0) (ok : z.m.mem p < 2^64) :
    word (ServicePlatformInitBytes.byte z) p = z.m.mem p := by
  have eq := (ServicePlatformFirstWrites.readback (fun _ => 0) p (z.m.mem p)).trans
    (Nat.mod_eq_of_lt ok)
  exact (ServicePlatformInitBytes.word_eq al eq.symm).trans eq

theorem off_at (i : Bool) {z : XSt} {m : Bytes}
    (frame : ∀ p, p%8 = 0 → (p < BootWrapped.stack i - 48 ∨ BootInterrupt.frame i + 120 ≤ p) → p ≠ BootPair.token i →
      p ≠ 0x101130 → z.m.mem p = word m p)
    (a : Nat) (stack : a < BootWrapped.stack i - 48 ∨ BootInterrupt.frame i + 120 ≤ a)
    (slot : a < BootPair.token i ∨ BootPair.token i + 8 ≤ a) (res : a < 0x101130 ∨ 0x101138 ≤ a) :
    ServicePlatformInitBytes.byte z a = m a := by
  apply ServicePlatformInitBytes.readback
  have aligned : (BootInterrupt.frame i + 120) % 8 = 0 := by cases i <;> rfl
  apply frame <;> omega

theorem off {z : XSt} {m : Bytes}
    (frame : ∀ p, p%8 = 0 → (p < 0x10cf18 ∨ 0x10cfc8 ≤ p) → p ≠ 0x109000 →
      p ≠ 0x101130 → z.m.mem p = word m p)
    (a : Nat) (stack : a < 0x10cf18 ∨ 0x10cfc8 ≤ a)
    (slot : a < 0x109000 ∨ 0x109008 ≤ a) (res : a < 0x101130 ∨ 0x101138 ≤ a) :
    ServicePlatformInitBytes.byte z a = m a :=
  off_at false frame a stack slot res

end FormLang.Architecture.ServicePlatformYieldStore
