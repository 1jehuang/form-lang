import FormLang.Architecture.ServicePlatformSnapshot
import FormLang.Architecture.BootGate
import FormLang.Architecture.ServicePlatformStepMarks

namespace FormLang.Architecture.ServicePlatformIntStub
open BootByteWalk ServicePlatformSnapshot ServicePlatformStepRead

/-- Fetch from post-hardware-push RAM under the interrupted job’s root. The six padding bytes
align the walked bytes with BootGate.base and precede the decoder's start.
Stop at the jump target without executing the common handler. -/
def runAt (t : Sys.KBootPages.Tenant) (pc : Nat) (m : Bytes) : Option (Nat × Nat × Bytes) := do
  guard (pc = 0x100229)
  let (bytes, post) ← gather t pc m 9
  let (vector, next) ← BootGate.decode ⟨(List.replicate 6 0 ++ bytes).toArray⟩ pc
  guard (next = 0x100239)
  pure (vector, next, post)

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
  rw [runAt, (windowExact v t 0x100229 9 (by decide)).1,
    ServicePlatformStepMarks.repeated t m 8, eq, linked h]
  rfl

theorem fetch (h : ServicePlatform.Handoff initial ram) (v : ServicePlatformAccess.Valid m)
    (same : ∀ a, 0x100229 ≤ a → a < 0x100232 → m a = ram a) :
    run 0x100229 m = some (128,0x100239,ServiceSupervisor.postRam m .a) :=
  fetch_at .a h v same

#print axioms fetch_at
end FormLang.Architecture.ServicePlatformIntStub
