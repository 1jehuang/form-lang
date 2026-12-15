import FormLang.Architecture.ServicePlatformYieldRun

namespace FormLang.Architecture.ServicePlatformYieldStore
open Backend.X64
open BootByteWalk (Bytes word readLE)
open ServicePlatformFirstWrites (put)

/-- The word machine's CALL agrees at every aligned address with the byte push. -/
theorem issued {x : XSt} {m : Bytes} (r : BootCallSite.Ready x false true)
    (mem : x.m.mem = word m) (a : Nat) (align : a%8 = 0) :
    (BootCallSite.issue BootCallSite.service x).m.mem a = word (put m 0x10cf48 0x100326) a := by
  have eq : (BootCallSite.issue BootCallSite.service x).m.mem a =
      if a = 0x10cf48 then 0x100326 else x.m.mem a :=
    congrFun (BootCallSite.issued r).2.2.2.1 a
  rw [eq, mem]
  by_cases hit : a = 0x10cf48
  · subst a
    rw [ite_eq_left rfl, ServicePlatformFirstWrites.readback]
  rw [ite_eq_right hit]
  have interval (v n : Nat) (lo : a ≤ v) (hi : v+n ≤ a+8) :
      readLE m v n = readLE (put m 0x10cf48 0x100326) v n := by
    induction n generalizing v with
    | zero => rfl
    | succ n ih =>
      rw [readLE, readLE, ServicePlatformFirstWrites.off m 0x10cf48 0x100326 v (by omega),
        ih (v+1) (by omega) (by omega)]
  exact interval a 8 (Nat.le_refl _) (Nat.le_refl _)

theorem read {z : XSt} {p : Nat} (al : p%8 = 0) (ok : z.m.mem p < 2^64) :
    word (ServicePlatformInitBytes.byte z) p = z.m.mem p := by
  have eq := (ServicePlatformFirstWrites.readback (fun _ => 0) p (z.m.mem p)).trans
    (Nat.mod_eq_of_lt ok)
  exact (ServicePlatformInitBytes.word_eq al eq.symm).trans eq

theorem off {z : XSt} {m : Bytes}
    (frame : ∀ p, p%8 = 0 → (p < 0x10cf18 ∨ 0x10cfc8 ≤ p) → p ≠ 0x109000 →
      p ≠ 0x101130 → z.m.mem p = word m p)
    (a : Nat) (stack : a < 0x10cf18 ∨ 0x10cfc8 ≤ a)
    (slot : a < 0x109000 ∨ 0x109008 ≤ a) (res : a < 0x101130 ∨ 0x101138 ≤ a) :
    ServicePlatformInitBytes.byte z a = m a := by
  apply ServicePlatformInitBytes.readback
  apply frame <;> omega

end FormLang.Architecture.ServicePlatformYieldStore
