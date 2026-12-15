import FormLang.Backend.X64GuestFetch
import FormLang.Architecture.ServicePlatformStepWidth
import FormLang.Backend.X64ShippedPaired

namespace FormLang.Architecture.ServicePlatformInvokeDecode
open Backend.X64 Backend.X64ShippedAccept BootByteWalk ServiceLoader
open Backend.X64ShippedPaired (staged_paired)

/-- Only the instruction prefix must match the linked image. The rest of the
fetch window may extend beyond the text segment, including at RET. -/
theorem decode {m : Bytes} {p : Int} {i : XInstr}
    (text : ∀ a, 0x200000 ≤ a → a < 0x2001c2 → m a = staged[0x19000+(a-0x200000)]?.getD 0)
    (f : fetchX Invoke.program p = some i) :
    dec (bytesOf (ServiceLoader.block m (Guest.Fetch.rip p) 15)) =
      some (withRel (relAt Invoke.program p.toNat i) i, blen i) := by
  have c := Guest.Fetch.instruction staged_paired .a f
  have prefixEq : (block m (Guest.Fetch.rip p) 15).take (blen i) =
      Guest.Fetch.slice staged p (blen i) := by
    apply List.ext_getElem
    · simp only [List.length_take, block, List.length_ofFn, c.size.2,
        Nat.min_eq_left (ServicePlatformStepWidth.width i)]
    intro j _ hj
    rw [c.size.2] at hj
    have bounds := c.bounds
    simp only [List.getElem_take, block, List.getElem_ofFn]
    rw [text _ (by omega) (by omega), (c.byte hj).1]
    rfl
  rw [← List.take_append_drop (blen i) (block m (Guest.Fetch.rip p) 15), prefixEq,
    bytesOf, List.map_append]
  exact c.decoded _

#print axioms decode
end FormLang.Architecture.ServicePlatformInvokeDecode
