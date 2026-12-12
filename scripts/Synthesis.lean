import FormLang.Architecture.Dispatch

open FormLang.Architecture.Synthesis Dispatch Action Scheduler.Plan

def key (p : Policy) := (p tick, p peek)

def traces : Nat → List (List Action)
  | 0 => [[]]
  | n+1 => (traces n).flatMap fun xs => [tick :: xs, peek :: xs]

def prices (p : Policy) :=
  let c := designs.mix.totalPrice p work
  (c.get .instr, c.get .load, c.get .store)

def main : IO Unit := do
  let mut cases := 0
  for n in [:6] do
    for xs in traces n do
      for examples in [training, [], [optimizeTick], training ++ training] do
        for seed in [[], [optimizeTick], [optimizePeek], training] do
          for ok in [unrestricted, fun _ => false, fun p => p tick == baseline,
                     fun p => p peek == arithmetic] do
            let out := Grammar.solve designs examples fallback xs ok seed
            let full := designs.mix.workloadFrontier xs ok (seed ++ Grammar.discover examples fallback xs)
            let left := out.map key
            let right := full.map key
            unless left.all right.contains && right.all left.contains do
              throw <| IO.userError s!"Mismatch on {repr xs}: {repr left} vs {repr right}"
            cases := cases + 1
  IO.println s!"{cases} pruned vs exhaustive comparisons passed"
  IO.println s!"Skipped branches: {groups.map (Branch.skip unrestricted [optimizeTick])}"
  IO.println s!"Winner (tick, peek): {repr (key winner)}"
  IO.println s!"Instructions, loads, stores: {prices fallback} -> {prices winner}"
