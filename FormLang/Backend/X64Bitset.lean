import FormLang.Backend.X64GuestLow
import FormLang.Sys.KBitset

/-!
# Count on either live low-address body

For the same bit string, different accounts, epochs, surrounding memory,
registers, and even different accepted ELF images cannot change the result.
Execution uses CPL3 with a permitted cached data translation. Entry is after
the wrapper prologue, and the body exit precedes its register moves. No
assumption that the two surrounding supervisors take the same amount of time.
-/
namespace FormLang.Backend.X64.Guest.Low
open Sys KBitset KService PairedService

theorem count {b tenant owner epoch bits x y n}
    (h : Input b tenant (request owner epoch bits)) (fits : bits.length < 256)
    (e : Entry b tenant (request owner epoch bits) x)
    (path : XSteps guestProgram 0 x stop y n) :
    reply y = .result (UInt8.ofNat (bits.count true)) ∧ y.m.mem = x.m.mem ∧
    n ≤ 95 * bits.length + 60 := by
  have post := every_return h e path
  refine ⟨?_,post.mem,?_⟩
  · rw [post.answer]; simp [request, exact_count bits fits]
  · simpa [request,encode] using post.bound

theorem count_isolated {bits : List Bool} {b t i j x y n b' t' i' j' x' y' n'}
    (fits : bits.length < 256)
    (a : Input b t (request i j bits)) (a' : Input b' t' (request i' j' bits))
    (e : Entry b t (request i j bits) x) (e' : Entry b' t' (request i' j' bits) x')
    (r : XSteps guestProgram 0 x stop y n) (r' : XSteps guestProgram 0 x' stop y' n') :
    reply y = reply y' ∧ y.m.mem = x.m.mem ∧ y'.m.mem = x'.m.mem := by
  have left := count a fits e r
  have right := count a' fits e' r'
  exact ⟨left.1.trans right.1.symm,left.2.1,right.2.1⟩

end FormLang.Backend.X64.Guest.Low
