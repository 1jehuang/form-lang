import FormLang.Backend.Rv64

namespace FormLang.Experiments.IpcRv64
open FormLang.Isa FormLang.Sys FormLang.Backend.Rv64

/-- Kernel words 0 = running endpoint, 1 and 2 = endpoint inboxes.
A send is synchronous: deposit a0 (Isa r5), select the peer, deliver its inbox. -/
def handoff (peer : Nat) : Stmt :=
  .seq (.basic (.li 1 (1 + peer))) <| .seq (.basic (.st 1 5)) <|
  .seq (.basic (.li 2 peer)) <| .seq (.basic (.st 0 2)) (.basic (.ld 5 1))

def send : Stmt := .seq (.basic (.li 0 0)) <|
  .seq (.basic (.ld 1 0)) (.ifz 1 (handoff 1) (handoff 0))

end FormLang.Experiments.IpcRv64

open FormLang FormLang.Isa FormLang.Sys FormLang.Backend.Rv64 FormLang.Experiments.IpcRv64 in
def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected assembly output path")
  let .ok code := lowerA (compile send) | throw (IO.userError "RV64 lowering failed")
  -- The standalone backend ends in ECALL. Embed the same body as an M-mode leaf.
  unless code.getLast? == some .ecall do throw (IO.userError "missing halt sentinel")
  IO.FS.writeFile path <| ".text\n.global ipc_send\nipc_send:\n" ++
    String.join (code.dropLast.map fun i => s!".4byte {i.encode}\n") ++ "ret\n"
