import FormLang.Stage2.ImportsGuestSafeIndex
import FormLang.Stage2.ImportsGuestSafeLocal
import FormLang.Stage2.ImportsGuestSafeReference

/-!
# Reached instruction bounds for the slot 9 resolver

The measure at `next_line` counts unspent source tickets, suspended
suffixes and the current suffix. Induction re-enters the very same
instruction guard, whether by copying a row, descending or returning.
The initial file index proves the measure fits on either snapshot layout.
-/
namespace FormLang.Stage2.ImportsGuest.Safety

private theorem dfs (fuel : Nat) : Next fuel := by
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro xs k e s a b dec
    have go : Next (credit xs k e (s.regs R.p)) := ih _ dec
    have range := a.text.range
    have le := a.text.le
    refine .branch (by import_bounds) (fun _ => done a b go) ?_
    intro nz
    have live : s.mem (s.regs R.p) ≠ 0 := of_decide_eq_false nz
    have lt := Nat.lt_of_le_of_ne le (fun eq => live (eq ▸ a.text.zero))
    exact readLine a.text lt a.top (fun row => blank a b row go) (fun row => locals a b row go)
      (fun ref => reference a b ref go)

private theorem resolve : Resolve := by
  intro xs s a
  have cap := a.cap
  have charge := a.charge
  have out := a.out
  have room : Budget (s.regs R.heap) (s.regs R.out) 1850000 (weight xs + 0 + 1) :=
    ⟨by omega,by omega,Nat.le_refl _,by omega,by omega⟩
  iterate 4 refine .assign trivial ?_
  exact .label (visit a.db .root (show 5002 ≤ 5128 by decide) a.root.1 (.inl rfl) a.root.2 room
    (Nat.lt_succ_self _) (dfs _))

/-- The resolver initializes its own heap, stack and output cursors. -/
theorem entry (s : St) : Guard B.entry s := index resolve s

/-- Every reached instruction of the actual lowering is safe, even if
arbitrary initial words lead to a rejection rather than a resolved file. -/
theorem reachable {s : Isa.MSt} {code : List Isa.Instr}
    (lower : NamedControl.lower B.entry = some code) (fit : Fits (NamedScalar.view 19 s)) :
    Backend.Rv64.ReachableSafe code LinuxSeed.guestWords 0 s := by
  obtain ⟨valid,rfl⟩ := NamedControl.lower_iff.mp lower
  have zero (p : Cursor) : NamedControl.offset p p = 0 := Nat.sub_self _
  have checked := @entry (NamedScalar.view 19 s) valid ⟨[],rfl⟩ s rfl fit
  rw [zero,Int.natCast_zero] at checked
  exact @checked

end FormLang.Stage2.ImportsGuest.Safety
