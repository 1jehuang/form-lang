import FormLang.Experiments.MyersLedger

/-! Standalone proof report. No benchmark numbers or trace inputs are needed. -/
open FormLang FormLang.BoundLedger FormLang.MyersLedger

-- Concrete price regressions are independent of machine timing.
example : work 704 = 81000 := by decide
example : work 375 = 63639 := by decide
example : work 374 = 63540 := by decide
example : work 0 = 6750 := by decide
example : ¬ LowerBound iface spec (floorAt 704) := no_full_transfer
example : ¬ LowerBound iface spec (floorAt 375) := no_half_transfer
example : ¬ (radius_bound 374).claim.ledger.Holds := blocked 374 (by decide)
example : ¬ Bound (I := iface) spec [rule 375] (floorAt 704) := weaker_insufficient

private def fmt (n : Nat) :=
  if n < 1000 then toString n else
    s!"{n / 1000},{((toString (1000+n%1000)).drop 1).toString}"

-- Use a state only to evaluate the constant price projections. In particular,
-- do not run a recursive edit-distance computation on the test state.
private def point : State :=
  ⟨fun _ => ⟨List.replicate 750 0, List.length_replicate⟩, fun _ _ => 0, 0⟩

private def row (r : Nat) (ok : Meets iface spec (.op r)) : String :=
  let c := openTrial r ok
  s!"| {r} | {fmt (work r)} | {fmt ((c.floor point).get ())} | {fmt ((c.gap point).get ())} |"

def main : IO Unit := do
  let some schedule := Materialize.audit | throw (IO.userError "schedule audit incomplete")
  let some retained := keepAudit | throw (IO.userError "radius audit incomplete")
  IO.println "\n## Assumption ledger · proof models, not measured times\n"
  IO.println "**Fresh nine-word table.** The interface emits at most four new pair results per round."
  IO.println s!"The proof removes {Materialize.guesses.length - schedule.rules.length} extra restrictions.\n"
  IO.println "| Competitor restriction | Status |"
  IO.println "|---|---|"
  for (label, status) in Levenshtein.Schedule.schedule.toFnEvidence.audit Materialize.guesses do
    let text := match status with
      | .unresolved => "unresolved"
      | .necessary => "necessary"
      | .unnecessary => "unnecessary"
      | .environmental source => s!"environmental ({source})"
    IO.println s!"| {label} | {text} |"
  IO.println ""
  IO.println "The certified schedule needs 36 results and 9 rounds. Zero gap on this interface only (`Materialize.exact`).\n"
  IO.println "**Radius model.** Nine arbitrary 750-byte words, one fresh table, four lanes per sweep, 64-row blocks. Each operation selects one radius for all pairs. Guards and setup are free. This is a separate model even when the measured fixture has a different shape.\n"
  IO.println s!"* Full grid: {fmt (work 704)} steps. Retained rule: {String.intercalate ", " (retained.rules.map Rule.name)}. The weaker radius ≥ 375 guard is redundant here. Removing the full-grid rule breaks the bound (`weaker_insufficient`)."
  IO.println s!"* Counterexample: radius 375 is correct for every such input and saves {fmt (work 704 - work 375)} steps. Radius 374 saves a further {work 375 - work 374} steps (`narrower`). Neither old floor transfers."
  IO.println "* Same-scope comparison, allowing all radii and adaptive guards (`progress_gap`, `upper_savings`):\n"
  IO.println "| Correct radius | Steps | Sharp uniform floor | Gap to floor |"
  IO.println "|---:|---:|---:|---:|"
  IO.println (row 704 (safe 704 (by decide)))
  IO.println (row 375 (safe 375 (by decide)))
  IO.println (row 374 narrower)
  IO.println "\nAn all-equal input attains the uniform floor (`adaptive_price`, `uniform_ceiling`). The gap is a ceiling on possible savings, not a prediction. Next: derive input-dependent bounds or change the model."
  IO.println "\n**Machine optimality: open.** No cost-complete transfer to arbitrary native programs or CPU time is supplied. An empty extra-rule ledger never removes interface assumptions."
