import FormLang.Architecture.ServicePlatformUserTables
import FormLang.Architecture.ServiceStart

namespace FormLang.Architecture.ServicePlatformIntFrame
open Backend.X64
open BootByteWalk (Bytes word readLE)
open Sys.X86Trap (St)
open ServicePlatformFirstWrites (put readback)
open ServicePlatformFirstData (replace)
open ServicePlatformUserTables (Tables)

/-- Push the privilege-transition frame, with the interrupted IP already advanced. -/
def hardware (m : Bytes) (u : St) : Bytes :=
  let t := 8*u.rsp0
  let m := put m (t-8) u.ss
  let m := put m (t-16) (8*u.rsp)
  let m := put m (t-24) u.rflags
  let m := put m (t-32) u.cs
  put m (t-40) u.rip

/-- Normalize a no-error-code vector before the register saves. -/
def stub (m : Bytes) (top vec : Nat) : Bytes :=
  put (put m (top-48) 0) (top-56) vec

def saved (m : Bytes) (u : St) : Bytes :=
  stub (hardware m (ServiceStart.afterInt u)) (8*u.rsp0) 128

variable {m : Bytes} {u : St}

private theorem frameTop (i : Bool) : BootInterrupt.frame i + 176 = BootPair.token i + 16384 := by
  cases i <;> rfl

theorem hardware_off_at (i : Bool) (m : Bytes) (top : 8*u.rsp0 = BootPair.token i + 16384) (a : Nat)
    (outside : a < BootInterrupt.frame i + 136 ∨ BootPair.token i + 16384 ≤ a) : hardware m u a = m a := by
  have := frameTop i
  simp only [hardware, top]
  iterate 5 rw [ServicePlatformFirstWrites.off _ _ _ _ (by omega)]

theorem hardware_tables_at (i : Bool) (h : Tables m) (top : 8*u.rsp0 = BootPair.token i + 16384) :
    Tables (hardware m u) := by
  simp only [hardware, top]
  iterate 5 refine Tables.write ?_ _ _ (by cases i <;> decide)
  exact h

theorem off_at (i : Bool) (m : Bytes) (top : 8*u.rsp0 = BootPair.token i + 16384) (a : Nat)
    (outside : a < BootInterrupt.frame i + 120 ∨ BootPair.token i + 16384 ≤ a) : saved m u a = m a := by
  have := frameTop i
  rw [saved, stub, top, ServicePlatformFirstWrites.off _ _ _ _ (by omega),
    ServicePlatformFirstWrites.off _ _ _ _ (by omega)]
  exact hardware_off_at i m (u := ServiceStart.afterInt u) top a (by omega)

theorem tables_at (i : Bool) (h : Tables m) (top : 8*u.rsp0 = BootPair.token i + 16384) :
    Tables (saved m u) := by
  rw [saved, stub, top]
  iterate 2 refine Tables.write ?_ _ _ (by cases i <;> decide)
  exact hardware_tables_at i h top

private theorem readPut {a : Nat} (align : a%8 = 0) (m : Bytes) (p v : Nat)
    (aligned : p%8 = 0) : word (put m p v) a = if a = p then v % 2^64 else word m a := by
  split
  · subst a; exact readback m p v
  · have away (q n : Nat) (sep : q+n ≤ p ∨ p+8 ≤ q) :
        readLE (put m p v) q n = readLE m q n := by
      induction n generalizing q with
      | zero => rfl
      | succ n ih => rw [readLE, readLE.eq_2 m q n,
          ServicePlatformFirstWrites.off _ _ _ _ (by omega), ih _ (by omega)]
    exact away a 8 (by omega)

private theorem hardwareWords (i : Bool) (init : ServiceStart.Initial i u) (top : 8*u.rsp0 = BootPair.token i + 16384)
    (m : Bytes) (a : Nat) (align : a%8 = 0) :
    word (hardware m (ServiceStart.afterInt u)) a =
      if a = BootPair.token i + 16384 - 40 then u.rip+2 else
      if a = BootPair.token i + 16384 - 32 then 0x23 else
      if a = BootPair.token i + 16384 - 24 then u.rflags else
      if a = BootPair.token i + 16384 - 16 then 8*u.rsp else
      if a = BootPair.token i + 16384 - 8 then u.ss else word m a := by
  simp only [hardware, ServiceStart.afterInt, top, init.pc, init.cs, init.flags, init.sp, init.ss]
  iterate 5 rw [readPut align _ _ _ (by cases i <;> decide)]

theorem words_at (i : Bool) (init : ServiceStart.Initial i u) (top : 8*u.rsp0 = BootPair.token i + 16384)
    (cur : word m 0x101128 = BootPair.token i) (s : XSt) (gf : Nat → Nat) (a : Nat) (align : a%8 = 0) :
    word (saved m u) a = (BootInterrupt.install (replace s m) i
      (BootGate.trap .yield (ServiceStart.afterInt u) gf)).m.mem a := by
  rw [saved, stub, top, readPut align _ _ _ (by cases i <;> decide),
    readPut align _ _ _ (by cases i <;> decide), hardwareWords i init top m a align]
  by_cases eq : a = 0x101128
  · subst a
    cases i <;> simp +decide only [BootInterrupt.install, BootInterrupt.current, ite_false,
      ite_true, cur]
  simp only [BootInterrupt.install, show BootInterrupt.current = 0x101128 by rfl, ite_eq_right eq]
  cases i <;> rfl

theorem hardware_off (m : Bytes) (top : 8*u.rsp0 = 0x10d000) (a : Nat)
    (outside : a < 0x10cfd8 ∨ 0x10d000 ≤ a) : hardware m u a = m a :=
  hardware_off_at false m top a outside

theorem hardware_tables (h : Tables m) (top : 8*u.rsp0 = 0x10d000) : Tables (hardware m u) :=
  hardware_tables_at false h top

theorem off (m : Bytes) (top : 8*u.rsp0 = 0x10d000) (a : Nat)
    (outside : a < 0x10cfc8 ∨ 0x10d000 ≤ a) : saved m u a = m a :=
  off_at false m top a outside

theorem tables (h : Tables m) (top : 8*u.rsp0 = 0x10d000) : Tables (saved m u) :=
  tables_at false h top

theorem words (init : ServiceStart.Initial false u) (top : 8*u.rsp0 = 0x10d000)
    (cur : word m 0x101128 = 0x109000) (s : XSt) (gf : Nat → Nat) (a : Nat) (align : a%8 = 0) :
    word (saved m u) a = (BootInterrupt.install (replace s m) false
      (BootGate.trap .yield (ServiceStart.afterInt u) gf)).m.mem a :=
  words_at false init top cur s gf a align

end FormLang.Architecture.ServicePlatformIntFrame
