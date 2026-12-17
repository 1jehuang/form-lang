import FormLang.Stage2.RegisterGuestLinuxCall
import FormLang.Stage2.GuestCarry

/-!
# Discharging slot 8 dynamic safety on a returned call

A bad guest address leads to exit(125), disjoint from RET. A native ADD
carry is therefore the only residual for agreement with the natural-number
path. The executable check replays the native bytes, not the assembler's
source or its predicted output. The count supplied to it includes RET.
-/
namespace FormLang.Stage2.RegisterGuest
open LinuxSeed
open LinuxExec (Window State Entry Steps returnIP)
open TermGuest (NoCarry Wrapped replay checkAdds)

variable {bs : Artifact.Bytes} {w : Window} {x y : State} {start n : Nat} {t : St}

theorem safe_of_return (ok : verify bs = true) (entry : Entry w x)
    (addr : address bs 8 = some (imageBase+start)) (steps : Steps bs w.env start x returnIP y n)
    (clean : NoCarry bs w.env start x) : Safe w x := by
  obtain ⟨_,_,_,_,_,g⟩ := Linux.verified ok
  exact (g.at_address addr).safe_of_return entry.rel steps clean

theorem safe_of_check (ok : verify bs = true) (entry : Entry w x)
    (addr : address bs 8 = some (imageBase+start)) (checked : checkAdds bs w.env n start x = true) :
    Safe w x := by
  obtain ⟨⟨_,steps⟩,clean⟩ := (TermGuest.checkAdds_iff ok).mp checked
  exact safe_of_return ok entry addr steps clean

theorem safe_or_wrapped (ok : verify bs = true) (entry : Entry w x)
    (addr : address bs 8 = some (imageBase+start)) (steps : Steps bs w.env start x returnIP y n) :
    Safe w x ∨ Wrapped bs w.env start x n y := by
  obtain ⟨_,_,_,_,_,g⟩ := Linux.verified ok
  exact (g.at_address addr).safe_or_wrapped ok entry.rel steps

/-- Without any range or no-carry hypothesis, disagreement would exhibit
an actual overflowing ADD, with prefix and suffix of this very execution. -/
theorem invocation_or_wrapped (ok : verify bs = true) (entry : Entry w x)
    (run : Run B.entry (named w x) B.halt t) (addr : address bs 8 = some (imageBase+start))
    (steps : Steps bs w.env start x returnIP y n) :
    Invocation bs w x y t ∨ Wrapped bs w.env start x n y :=
  (safe_or_wrapped ok entry addr steps).imp_left fun safe =>
    verified_return ok entry safe run addr steps

/-- Successful replay both supplies the actual primitive execution and
identifies its final state with the one predicted by the named path. -/
theorem replay_invocation (ok : verify bs = true) (entry : Entry w x)
    (run : Run B.entry (named w x) B.halt t) (addr : address bs 8 = some (imageBase+start))
    (checked : replay bs w.env n start x = some y) :
    Steps bs w.env start x returnIP y n ∧ Invocation bs w x y t := by
  obtain ⟨steps,clean⟩ := (TermGuest.replay_iff ok).mp checked
  exact ⟨steps,verified_return ok entry (safe_of_return ok entry addr steps clean) run addr steps⟩

end FormLang.Stage2.RegisterGuest
