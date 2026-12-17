import FormLang.Architecture.ServiceResidentExpiration

namespace FormLang.Architecture.ServiceResidentWitnessElf.Burst
open Backend.X64
open BootByteWalk (Bytes word)
open ServicePilotLiveDecode (bytes)
open ServiceResidentDma (reserved)
open BootCacheWalk (Ready)
open Sys.KBootPages (Tenant privateByte)
open X86 (MSt)
open Fence (Outside Alike Probes)
open Interrupt (Mark Line Change Track Cut Visit Observed Sound Located)
/-- Write the device view back only to exterior aligned quadwords. The
normalized page tables, unaligned keys and any model bits above the
low 64 are not targets. In particular this is not a reload of the ELF. -/
def merge (m : Bytes) (p : Nat → Nat) (a : Nat) : Nat :=
  if (0x100000 ≤ a ∧ a < 0x800000) ∨ a % 8 ≠ 0 then p a
  else p a / 2^64 * 2^64 + word m a

def machine (m : Bytes) (s : MSt) : MSt := {s with mem := merge m s.mem}
def put (m : Bytes) (x : XSt) : XSt := {x with m := machine m x.m}

def walked (m : Bytes) (p : Option X86.Leaf × Nat × (Nat → Nat)) :=
  (p.1,p.2.1,merge m p.2.2)

def mapped (m : Bytes) (p : Option Nat × (Nat → Nat → Option Nat) × Nat × (Nat → Nat)) :=
  (p.1,p.2.1,p.2.2.1,merge m p.2.2.2)

variable {b : ByteArray} {t : Tenant} {s : MSt} {p : Nat → Nat} {m n : Bytes}
  {va a l k i : Nat} {wr : Bool} {x y : XSt}

theorem inside (m : Bytes) (p : Nat → Nat) (h : reserved a) : merge m p a = p a :=
  ite_eq_left (Or.inl h)

theorem update (m : Bytes) (p : Nat → Nat) (h : reserved a) (v : Nat) :
    merge m (X86.upd p a v) = X86.upd (merge m p) a v := by
  funext i
  by_cases eq : i = a
  · subst i
    rw [inside _ _ h]
    simp only [X86.upd, ite_true]
  · simp only [merge, X86.upd, ite_eq_right eq]

theorem table {a : Nat} (p : ServicePilotDenied.TableByte t a) : reserved a := by
  cases t <;> simp only [ServicePilotDenied.TableByte, Sys.KBootPages.root, reserved] at * <;> omega

theorem arena {a : Nat} (p : privateByte t a) : reserved a := by
  cases t <;> simp only [privateByte, Sys.KBootPages.root, reserved] at * <;> omega

#print axioms inside
#print axioms update
#print axioms table
#print axioms arena

end FormLang.Architecture.ServiceResidentWitnessElf.Burst
