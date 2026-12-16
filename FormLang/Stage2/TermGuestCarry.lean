import FormLang.Stage2.TermGuest
import FormLang.Stage2.GuestCarry

/-!
# Discharging reachable safety from a native observation

On a completed call, *no* memory-range premise is needed. A bad guest
address would have forced the disjoint exit(125) endpoint. The remaining
side condition is given a check using just the native decoder, machine
state and primitive instruction count. It is not a test of the verdict.
-/
namespace FormLang.Stage2.TermGuest
open LinuxSeed LinuxExec

variable {bs : Artifact.Bytes} {w : Window} {x y : State} {start n : Nat}

/-- A completed slot-11 call with no native ADD carry discharges all the
Form-side bounds, including those for accesses to dirty RAM. -/
theorem safe_of_return (ok : verify bs = true) (entry : Entry w x)
    (addr : address bs 11 = some (imageBase+start)) (steps : Steps bs w.env start x returnIP y n)
    (clean : NoCarry bs w.env start x) : Safe w x := by
  obtain ⟨_,_,g⟩ := verified_guest ok
  exact (g.at_address addr).safe_of_return entry.rel steps clean

theorem safe_of_check (ok : verify bs = true) (entry : Entry w x)
    (addr : address bs 11 = some (imageBase+start)) (steps : Steps bs w.env start x returnIP y n)
    (checked : checkAdds bs w.env n start x = true) : Safe w x :=
  safe_of_return ok entry addr steps ((checkAdds_iff ok).mp checked).2

theorem accept_of_check (ok : verify bs = true) (entry : Entry w x)
    (addr : address bs 11 = some (imageBase+start)) (steps : Steps bs w.env start x returnIP y n)
    (checked : checkAdds bs w.env n start x = true) (flag : (view w y).mem 524287 = 1) :
    ∃ u left, TermHeap.Accept (view w x).mem u left ∧ (view w y).mem 524286 = u.mem 524286 ∧
      ∀ a, a < guestWords → (view w y).mem a = u.mem a :=
  accept_of_return ok entry (safe_of_check ok entry addr steps checked) addr steps flag

/-- With just a native return, the exact residual is a reached ADD whose
carry flag is set, with its prefix and suffix in this very execution. -/
theorem safe_or_wrapped (ok : verify bs = true) (entry : Entry w x)
    (addr : address bs 11 = some (imageBase+start)) (steps : Steps bs w.env start x returnIP y n) :
    Safe w x ∨ Wrapped bs w.env start x n y := by
  obtain ⟨_,_,g⟩ := verified_guest ok
  exact (g.at_address addr).safe_or_wrapped ok entry.rel steps

/-- No assumption on natural addition or memory addresses. A spurious
acceptance would require an actual native carry event. -/
theorem accept_or_wrapped (ok : verify bs = true) (entry : Entry w x)
    (addr : address bs 11 = some (imageBase+start)) (steps : Steps bs w.env start x returnIP y n)
    (flag : (view w y).mem 524287 = 1) :
    (∃ u left, TermHeap.Accept (view w x).mem u left ∧ (view w y).mem 524286 = u.mem 524286 ∧
      ∀ a, a < guestWords → (view w y).mem a = u.mem a) ∨ Wrapped bs w.env start x n y :=
  (safe_or_wrapped ok entry addr steps).imp_left fun safe =>
    accept_of_return ok entry safe addr steps flag

/-- Direct executable criterion. Neither a native nor a Form execution
trace, nor even the output bit, is an input premise. -/
theorem replay_verdict (ok : verify bs = true) (entry : Entry w x)
    (addr : address bs 11 = some (imageBase+start)) (checked : replay bs w.env n start x = some y) :
    Steps bs w.env start x returnIP y n ∧ ∃ t, Returned w x t y start ∧
      Verdict (view w x).mem t.mem := by
  obtain ⟨run,clean⟩ := (replay_iff ok).mp checked
  exact ⟨run,verified_return ok entry (safe_of_return ok entry addr run clean) addr run⟩

end FormLang.Stage2.TermGuest
