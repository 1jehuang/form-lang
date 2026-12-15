import FormLang.Architecture.ServiceResidentPollWindow

namespace FormLang.Architecture.ServiceResident.ResidentPoll
open ServiceResidentWitnessElf
open ServiceResidentWitnessElf.Traffic (Op Walk)

/-- Both directions are immediately ready until sample n. -/
def cut (n : Nat) (v : UInt8) : ServicePilotWirePoll.Status :=
  fun k => if k < n then 0x21 else v

private theorem before_cut (front : List Op) (v : UInt8) :
    Walk (cut front.length v) 0 front front.length true front := by
  suffices ∀ i n, i + front.length = n → Walk (cut n v) i front n true front from
    this 0 _ (Nat.zero_add _)
  induction front with
  | nil => intro i n eq; subst n; exact .done i
  | cons op ops ih =>
    intro i n eq
    rw [List.length_cons] at eq
    refine .move (j := i+1) ?_ (ih _ n (by omega))
    refine Traffic.ready (n := 0) (by intro k hk; omega) ?_ (by intro; decide)
    unfold Traffic.Ready cut
    rw [ite_eq_left (show i+0 < n by omega)]
    cases op.transmit <;> decide

private theorem quiet_cut (n : Nat) (tx : Bool) (m : Nat) :
    Traffic.Quiet (cut n 0) tx n m := by
  intro k _
  unfold cut
  rw [ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right n k))]
  cases tx <;> decide

theorem error_cut (front : List Op) (op : Op) (rest : List Op) :
    Walk (cut front.length 0x3f) 0 (front ++ op :: rest) (front.length+1) false front := by
  refine Traffic.error_at (n := 0) (before_cut front _) (by intro k hk; omega) ?_ (by intro; decide) rest
  unfold cut
  rw [Nat.add_zero, ite_eq_right (Nat.lt_irrefl front.length)]
  decide

theorem silence_cut (front : List Op) (op : Op) (rest : List Op) (fixed : op.waits = false) :
    Walk (cut front.length 0) 0 (front ++ op :: rest) (front.length+1000000) false front :=
  Traffic.timeout_at (before_cut front _) fixed (quiet_cut _ _ _) rest

theorem idle_cut (front : List Op) (a : UInt8) (rest : List Op) :
    ∀ j pass xs, ¬ Walk (cut front.length 0) 0 (front ++ .idle a :: rest) j pass xs :=
  Abort.blocked (before_cut front _) (quiet_cut _ _)

#print axioms error_cut
#print axioms silence_cut
#print axioms idle_cut
end FormLang.Architecture.ServiceResident.ResidentPoll
