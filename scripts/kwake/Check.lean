import FormLang.Sys.KWake

-- From repo root: lake build FormLang.Sys.KWake && lake env lean --run scripts/kwake/Check.lean
open FormLang FormLang.Sys Isa KWake KWake.Sample

private def push (x : Nat) : Sys Unit := do
  pipeArgs
  setImm (arg 2) x
  send channel

private def pop : Sys Unit := do
  pipeArgs
  receive channel

private def poke (a v : Nat) : Sys Unit := do
  setImm (arg 10) a
  setImm (arg 11) v
  store (arg 10) (arg 11)

private def check (name : String) (p : Sys Unit) (s : MSt) (ok : MSt → Bool) : IO Unit := do
  let some (t,c) := run p s 256 | throw (IO.userError s!"{name}: exhausted fuel")
  unless ok t do throw (IO.userError s!"{name}: wrong machine state")
  IO.println s!"PASS {name}: {showCost c}"

private def stranded (s : MSt) : Bool := s.mem 100 != 0 && s.mem 80 == 0 && s.regs 20 == 0

def main : IO Unit := do
  check "block, skip, wake, select, consume" program initial fun t =>
    t.regs 6 == 64 && t.mem 60 == 68 && t.regs 3 == 1 && t.regs 4 == 42 &&
    t.mem 100 == 0 && t.mem 80 == 1 && t.mem 76 == 1 && t.mem 84 == 0
  let solo := KReady.sample 0 9 0
  check "repeated empty, stale output, idle" (do setImm (arg 4) 88; pop; pop; pick) solo fun t =>
    t.regs 3 == 0 && t.regs 4 == 88 && t.mem 80 == 0 && t.regs 20 == 0 && t.mem 60 == 68
  check "send first, zero is data" (do push 0; pop; pick) solo fun t =>
    t.regs 3 == 1 && t.regs 4 == 0 && t.mem 100 == 0 && t.mem 80 == 1 && t.regs 20 == 1
  check "full preserves noncanonical flag and slots" (do push 7; push 8; poke 80 9; push 99) solo fun t =>
    t.regs 3 == 0 && t.mem 80 == 9 && t.mem 100 == 2 && t.mem 103 == 7 && t.mem 104 == 8
  check "wrap and reblock" (do push 7; push 8; pop; push 9; pop; pop; pop) solo fun t =>
    t.regs 3 == 0 && t.regs 4 == 9 && t.mem 80 == 0 && t.mem 100 == 0 &&
    t.mem 101 == 1 && t.mem 102 == 1
  check "only reader ready, final probe" (do pop; push 17; pick) solo fun t =>
    t.regs 20 == 1 && t.mem 60 == 68 && t.mem 100 == 1 && t.mem 80 == 1
  -- Deliberately broken variants MUST strand data. Neither is a Trace step.
  check "negative: omit publication" (do pop; setImm (arg 2) 17; KPipe.send; pick) solo stranded
  check "negative: split check and sleep" (do
    pipeArgs
    KPipe.receive
    ifZero (arg 3) (do push 17; poke 80 0) (pure ())
    pick) solo stranded

#print axioms KWake.no_lost_wakeup
#print axioms KWake.dispatch
