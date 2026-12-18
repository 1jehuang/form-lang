import FormLang.Sys.KWake

-- From repo root: lake build FormLang.Sys.KWake && lake env lean --run scripts/kwake/Check.lean
open FormLang FormLang.Sys Isa KWake KWake.Sample

private def seq (xs : List Stmt) : Stmt := xs.foldr .seq .skip

private def push (x : Nat) : Stmt := seq [pipeArgs, .basic (.li 2 x), send channel]
private def pop : Stmt := .seq pipeArgs (receive channel)

private def poke (a v : Nat) : Stmt :=
  seq [.basic (.li 10 a), .basic (.li 11 v), .basic (.st 10 11)]

private def check (name : String) (p : Stmt) (s : MSt) (expected : Cost Res)
    (ok : MSt → Bool) : IO Unit := do
  let some (t,c) := exec 256 p s | throw (IO.userError s!"{name}: exhausted fuel")
  unless ok t do throw (IO.userError s!"{name}: wrong machine state")
  let counts := s!"instr={c.get .instr} load={c.get .load} store={c.get .store} " ++
    s!"branch={c.get .branch} flush={c.get .flush}"
  unless [Res.instr, .load, .store, .branch, .flush].all (fun r => c.get r == expected.get r) do
    throw (IO.userError s!"{name}: unexpected cost: {counts}")
  IO.println s!"PASS {name}: {counts}"

private def stranded (s : MSt) : Bool := s.mem 100 != 0 && s.mem 80 == 0 && s.regs 20 == 0

def main : IO Unit := do
  check "block, skip, wake, select, consume" program initial (mk 112 15 9 27) fun t =>
    t.regs 6 == 64 && t.mem 60 == 68 && t.regs 3 == 1 && t.regs 4 == 42 &&
    t.mem 100 == 0 && t.mem 80 == 1 && t.mem 76 == 1 && t.mem 84 == 0
  let solo := KReady.sample 0 9 0
  check "repeated empty, stale output, idle" (seq [.basic (.li 4 88), pop, pop, pick])
      solo (mk 52 9 2 14) fun t =>
    t.regs 3 == 0 && t.regs 4 == 88 && t.mem 80 == 0 && t.regs 20 == 0 && t.mem 60 == 68
  check "send first, zero is data" (seq [push 0, pop, pick]) solo (mk 89 12 7 23) fun t =>
    t.regs 3 == 1 && t.regs 4 == 0 && t.mem 100 == 0 && t.mem 80 == 1 && t.regs 20 == 1
  check "full preserves noncanonical flag and slots" (seq [push 7, push 8, poke 80 9, push 99])
      solo (mk 69 5 9 13) fun t =>
    t.regs 3 == 0 && t.mem 80 == 9 && t.mem 100 == 2 && t.mem 103 == 7 && t.mem 104 == 8
  check "wrap and reblock" (seq [push 7, push 8, pop, push 9, pop, pop, pop])
      solo (mk 168 16 19 36) fun t =>
    t.regs 3 == 0 && t.regs 4 == 9 && t.mem 80 == 0 && t.mem 100 == 0 &&
    t.mem 101 == 1 && t.mem 102 == 1
  check "only reader ready, final probe" (seq [pop, push 17, pick]) solo (mk 74 10 6 19) fun t =>
    t.regs 20 == 1 && t.mem 60 == 68 && t.mem 100 == 1 && t.mem 80 == 1
  -- Deliberately broken variants MUST strand data. Neither is a Trace step.
  check "negative: omit publication" (seq [pop, .basic (.li 2 17), KPipe.send, pick])
    solo (mk 64 10 4 16) stranded
  check "negative: split check and sleep"
    (seq [pipeArgs, KPipe.receive, .ifz 3 (seq [push 17, poke 80 0]) .skip, pick])
    solo (mk 71 10 5 18) stranded

#print axioms KWake.no_lost_wakeup
#print axioms KWake.dispatch
