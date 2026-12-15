import FormLang.Architecture.ServiceResidentRawFork

/-! Compare projected operations through a refused acknowledgement, before polling. -/
namespace FormLang.Architecture.ServiceResident.Raw
open Sys.KResident ServiceResidentWitnessElf

variable {h : Header} {s : State} {b : Batch} {w w2 bad bad2 : Bytes}
  {a a2 z z2 : List Entry} {e e2 : Entry}

private theorem echo_pass (x : Abort.Wire h s b w a e z bad) (nx : 17 ≤ bad.length)
    (rest : List Entry) (tail : List Traffic.Op) :
    Fork (Abort.ops h s b w) (Traffic.intake b ++
      (Traffic.exchange h.nonce (a ++ e :: rest) ++ tail)) := by
  have diff : Apart (Traffic.attempted h.nonce e bad) (e.ack h.nonce) :=
    (attempted x.miss nx).2.2.1
  rw [Abort.ops, x.echo, x.refused.stopped]
  simp only [Traffic.exchange, List.flatMap_append, List.flatMap_cons, List.append_assoc]
  apply Fork.prepend
  apply Fork.prepend
  apply Fork.prepend
  simpa only [List.append_nil, Traffic.exchange] using diff.rx.suffix [] (Traffic.exchange h.nonce rest ++ tail)

theorem echo_turn {h s b w a e z bad} (ok : Batch.Valid h s b) (x : Abort.Wire h s b w a e z bad)
    (nx : 17 ≤ bad.length) : Fork (Abort.ops h s b w) (Traffic.turn h s b) := by
  have _ := ok  -- Wire already carries the stopped publication projection.
  change Fork _ (Traffic.intake b ++ Traffic.exchange h.nonce (play s b).entries ++
    Traffic.advance (play s b).after.count)
  rw [List.append_assoc, x.entries]
  exact echo_pass x nx z _

private theorem echo_le (x : Abort.Wire h s b w a e z bad) (nx : 17 ≤ bad.length)
    (y : Abort.Wire h s b w2 a2 e2 z2 bad2) (ny : 17 ≤ bad2.length)
    (more : List Entry) (eq : a2 = a ++ more) (cut : e :: z = more ++ e2 :: z2) :
    Abort.ops h s b w = Abort.ops h s b w2 ∨ Fork (Abort.ops h s b w) (Abort.ops h s b w2) := by
  subst a2
  cases more with
  | cons i rest =>
    obtain rfl := (List.cons.inj cut).1
    right
    conv => rhs; rw [Abort.ops, y.echo, y.refused.stopped]
    simp only [List.append_assoc]
    exact echo_pass x nx rest _
  | nil =>
    obtain rfl := (List.cons.inj cut).1
    rw [Abort.ops, Abort.ops, x.echo, y.echo, x.refused.stopped, y.refused.stopped]
    simp only [List.append_nil]
    by_cases same : Traffic.attempted h.nonce e bad = Traffic.attempted h.nonce e bad2
    · left; rw [same]
    have diff : Apart (Traffic.attempted h.nonce e bad) (Traffic.attempted h.nonce e bad2) := by
      intro l r join
      have replay := (attempted x.miss nx).2.2.2 l
      rw [join] at replay
      exact same (replay.symm.trans ((attempted y.miss ny).2.2.2 r))
    exact .inr ((diff.rx.prepend _).prepend _)

theorem echo_apart {h s b w a e z bad w2 a2 e2 z2 bad2}
    (ok : Batch.Valid h s b) (x : Abort.Wire h s b w a e z bad)
    (nx : 17 ≤ bad.length) (y : Abort.Wire h s b w2 a2 e2 z2 bad2) (ny : 17 ≤ bad2.length) :
    Abort.ops h s b w = Abort.ops h s b w2 ∨ Fork (Abort.ops h s b w) (Abort.ops h s b w2) := by
  have _ := ok  -- Wire already carries the stopped publication projection.
  rcases List.append_eq_append_iff.mp (x.entries.symm.trans y.entries) with
    ⟨more,eq,cut⟩ | ⟨more,eq,cut⟩
  · exact echo_le x nx y ny more eq cut
  · exact (echo_le y ny x nx more eq cut).imp Eq.symm Fork.symm

#print axioms echo_apart
#print axioms echo_turn
end FormLang.Architecture.ServiceResident.Raw
