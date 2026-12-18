import FormLang.Backend.Rv64
import FormLang.Sys.Core
import FormLang.Sys.Lower

namespace FormLang.Experiments.IpcRv64
open FormLang FormLang.Isa FormLang.Sys FormLang.Backend.Rv64

/-- Synchronous delivery uses the existing a0 register. No message remains queued
while its recipient runs. Only the endpoint selector must change in memory. -/
def switchPeer : Sys Unit := do
  let selector ← imm 0
  let running ← load selector
  let one ← imm 1
  let peer ← FormLang.Sys.sub one running
  store selector peer

def send : Stmt := gen switchPeer

theorem switch_cost : costOf switchPeer = mk 5 1 1 0 0 := by simp_cost

theorem switch_run (s : MSt) : Steps (compile send) 0 s (compile send).length
    (srun send s) (mk 5 1 1 0 0) :=
  switch_cost ▸ sys_straight switchPeer rfl s

theorem switch_spec (s : MSt) :
    (srun send s).mem 0 = 1 - s.mem 0 ∧
    (srun send s).regs 5 = s.regs 5 ∧
    (∀ j, j ≠ 0 → (srun send s).mem j = s.mem j) := by
  let body : Stmt := .seq (.seq (.seq (.seq (.basic (.li 16 0)) (.basic (.ld 17 16)))
    (.basic (.li 18 1))) (.basic (.sub 19 18 17))) (.basic (.st 16 19))
  change (srun body s).mem 0 = _ ∧ (srun body s).regs 5 = _ ∧ ∀ j, j ≠ 0 → (srun body s).mem j = _
  simp [body, srun, execB, upd]
  intro j hj h
  exact (hj h).elim

/-- Every competitor, including inline assembly, needs a store if it obeys the
same memory-resident selector ABI. Not an RV64 cycle or whole-kernel bound. -/
theorem switch_store_lb {code : List Instr} {pc pc' : Int} {s t : MSt} {c : Cost Res}
    (run : Steps code pc s pc' t c) (valid : s.mem 0 ≤ 1)
    (switches : t.mem 0 = 1 - s.mem 0) : 1 ≤ c.get .store := by
  obtain ⟨w, len, covers⟩ := Lower.steps_writes run
  have changed : t.mem 0 ≠ s.mem 0 := by omega
  have h := covers 0 changed
  cases w <;> simp_all <;> omega

end FormLang.Experiments.IpcRv64

open FormLang FormLang.Isa FormLang.Sys FormLang.Backend.Rv64 FormLang.Experiments.IpcRv64 in
def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected assembly output path")
  let .ok code := lowerProgram (compile send) | throw (IO.userError "RV64 lowering failed")
  -- The standalone backend ends in ECALL. Embed the same body as an M-mode leaf.
  unless code.getLast? == some .ecall do throw (IO.userError "missing halt sentinel")
  IO.FS.writeFile path <| ".text\n.global ipc_send\nipc_send:\n" ++
    String.join (code.dropLast.map fun i => s!".4byte {i.encode}\n") ++ "ret\n"
