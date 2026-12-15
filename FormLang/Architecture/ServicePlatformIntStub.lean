import FormLang.Architecture.ServicePlatformSnapshot
import FormLang.Architecture.BootGate
import FormLang.Architecture.ServicePlatformStepMarks

namespace FormLang.Architecture.ServicePlatformIntStub
open BootByteWalk ServicePlatformSnapshot ServicePlatformStepRead

/-- Walk post-hardware-push RAM under the interrupted job’s root. Padding aligns
these bytes with BootGate.base. Stop before executing the common handler. -/
private def fetchStub (entry count padding : Nat) (t : Sys.KBootPages.Tenant) (pc : Nat)
    (m : Bytes) : Option (Nat × Nat × Bytes) := do
  guard (pc = entry)
  let (bytes, post) ← gather t pc m count
  let (vector, next) ← BootGate.decode ⟨(List.replicate padding 0 ++ bytes).toArray⟩ pc
  guard (next = 0x100239)
  pure (vector, next, post)

def runAt (t : Sys.KBootPages.Tenant) (pc : Nat) (m : Bytes) : Option (Nat × Nat × Bytes) :=
  fetchStub 0x100229 9 6 t pc m

/-- The eighth byte (CLD) confirms fallthrough but is not executed. -/
def exitAt (t : Sys.KBootPages.Tenant) (pc : Nat) (m : Bytes) : Option (Nat × Nat × Bytes) :=
  fetchStub 0x100232 8 15 t pc m

def run := runAt .a

variable {m ram initial : Bytes}

theorem linked (h : ServicePlatform.Handoff initial ram) :
    ServiceLoader.block ram 0x100229 9 = [0x6a,0,0x68,0x80,0,0,0,0xeb,7] := by
  have site := PairedImage.interrupt_site (admitted h ram).1
  have slice : (image ram ram).extract 0x1229 (0x1229+9) =
      PairedImage.interruptBytes.extract 6 15 := by
    rw [← site, ByteArray.extract_extract]; rfl
  refine (ServiceLoader.block_eq (b := image ram ram) (off := 0x1229)
    (by rw [size]; decide) ?_).trans ?_
  · intro j hj
    rw [read ram ram _ (by unfold Window; omega), physical, ite_eq_left (by omega)]
    exact congrArg ram (by omega)
  · rw [slice]; decide +kernel

theorem fetch_at (t : Sys.KBootPages.Tenant) (h : ServicePlatform.Handoff initial ram) (v : ServicePlatformAccess.Valid m)
    (same : ∀ a, 0x100229 ≤ a → a < 0x100232 → m a = ram a) :
    runAt t 0x100229 m = some (128,0x100239,ServiceSupervisor.postRam m t) := by
  have eq : ServiceLoader.block m 0x100229 9 = ServiceLoader.block ram 0x100229 9 := by
    apply congrArg List.ofFn
    funext j
    exact same _ (by omega) (by omega)
  rw [runAt, fetchStub, (windowExact v t 0x100229 9 (by decide)).1,
    ServicePlatformStepMarks.repeated t m 8, eq, linked h]
  rfl

theorem fetch (h : ServicePlatform.Handoff initial ram) (v : ServicePlatformAccess.Valid m)
    (same : ∀ a, 0x100229 ≤ a → a < 0x100232 → m a = ram a) :
    run 0x100229 m = some (128,0x100239,ServiceSupervisor.postRam m .a) :=
  fetch_at .a h v same

theorem exit_linked (h : ServicePlatform.Handoff initial ram) :
    ServiceLoader.block ram 0x100232 8 = [0x6a,0,0x68,0x81,0,0,0,0xfc] := by
  have site := PairedImage.interrupt_site (admitted h ram).1
  have slice : (image ram ram).extract 0x1232 (0x1232+8) =
      PairedImage.interruptBytes.extract 15 23 := by
    rw [← site, ByteArray.extract_extract]; rfl
  refine (ServiceLoader.block_eq (b := image ram ram) (off := 0x1232)
    (by rw [size]; decide) ?_).trans ?_
  · intro j hj
    rw [read ram ram _ (by unfold Window; omega), physical, ite_eq_left (by omega)]
    exact congrArg ram (by omega)
  · rw [slice]; decide +kernel

theorem exit_fetch (t : Sys.KBootPages.Tenant) (h : ServicePlatform.Handoff initial ram) (v : ServicePlatformAccess.Valid m)
    (same : ∀ a, 0x100232 ≤ a → a < 0x10023a → m a = ram a) :
    exitAt t 0x100232 m = some (129,0x100239,ServiceSupervisor.postRam m t) := by
  have eq : ServiceLoader.block m 0x100232 8 = ServiceLoader.block ram 0x100232 8 := by
    apply congrArg List.ofFn
    funext j
    exact same _ (by omega) (by omega)
  rw [exitAt, fetchStub, (windowExact v t 0x100232 8 (by decide)).1,
    ServicePlatformStepMarks.repeated t m 7, eq, exit_linked h]
  rfl

#print axioms fetch_at
#print axioms exit_linked
#print axioms exit_fetch
end FormLang.Architecture.ServicePlatformIntStub
