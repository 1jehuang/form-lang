import FormLang.Architecture.ServicePlatformIntDescriptor

namespace FormLang.Architecture.ServicePlatformInstallStore
open BootByteWalk BootIDT

def store (m : Bytes) (a v : Nat) : Bytes := fun j =>
  if a ≤ j ∧ j < a+2 then UInt8.ofNat (v/256^(j-a)) else m j

def gate (m : Bytes) (p addr flags : Nat) : Bytes :=
  store (store (store (store m p addr) (p+2) 8) (p+4) flags) (p+6) (addr/65536)

theorem off (m : Bytes) (p addr flags j : Nat) (h : j < p ∨ p+8 ≤ j) :
    gate m p addr flags j = m j := by
  simp (disch := omega) only [gate, store, ite_eq_right]

theorem pair (m : Bytes) (a v : Nat) : readLE (store m a v) a 2 = v%65536 := by
  simp (disch := omega) [readLE, store]
  omega

private theorem unchanged (m : Bytes) (a v j n : Nat) (h : j+n ≤ a ∨ a+2 ≤ j) :
    readLE (store m a v) j n = readLE m j n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [readLE, readLE, ih _ (by omega)]
    simp (disch := omega) only [store, ite_eq_right]

theorem read (m : Bytes) (p addr flags : Nat) :
    ServicePlatformIntDescriptor.read (gate m p addr flags) p =
      BootIDT.write (fun a => ServicePlatformIntDescriptor.read m a) p addr flags p := by
  simp (disch := omega) only [ServicePlatformIntDescriptor.read, BootIDT.write,
    gate, word, pair, unchanged]
  rfl

end FormLang.Architecture.ServicePlatformInstallStore
