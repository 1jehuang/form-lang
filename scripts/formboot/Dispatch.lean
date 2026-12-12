import FormLang.Sys.Core
import FormLang.Backend.X64

open FormLang FormLang.Isa FormLang.Sys

-- Word addresses for current and peer slots, token (0 retires), result slot.
-- Tokens are opaque kernel context pointers. Never chase a user pointer here.
def dispatch : Sys Unit := do
  store (arg 0) (arg 2)
  let peer ← load (arg 1)
  ifZero peer (store (arg 3) (arg 2)) (store (arg 3) peer)

def pick (resume peer : Nat) := if peer = 0 then resume else peer

theorem retire (peer : Nat) : pick 0 peer = peer := by
  unfold pick
  split <;> simp_all

private def saveRead : Stmt := .seq (.basic (.st 0 2)) (.basic (.ld 16 1))
private def choose : Stmt := .ifz 16 (.basic (.st 3 2)) (.basic (.st 3 16))

-- Exact memory footprint and decision, including the last-job case.
theorem dispatch_isa (s : MSt) (sep : s.regs 1 ≠ s.regs 0) :
    ∃ t c, Steps (compile (gen dispatch)) 0 s (compile (gen dispatch)).length t c ∧
      t.mem = upd (upd s.mem (s.regs 0) (s.regs 2)) (s.regs 3)
        (pick (s.regs 2) (s.mem (s.regs 1))) := by
  have read : (srun saveRead s).regs 16 = s.mem (s.regs 1) := by
    simp [saveRead, srun, execB, upd, sep]
  have code : gen dispatch = .seq saveRead choose := rfl
  by_cases h : s.mem (s.regs 1) = 0
  · refine ⟨_, _, sys_correct dispatch (by
      rw [code]
      exact .seq (straight_eval saveRead rfl s)
        (.ifz_z (read.trans h) (straight_eval (.basic (.st 3 2)) rfl _))), ?_⟩
    simp [saveRead, srun, execB, upd, pick, h]
  · refine ⟨_, _, sys_correct dispatch (by
      rw [code]
      exact .seq (straight_eval saveRead rfl s)
        (.ifz_nz (read ▸ h) (straight_eval (.basic (.st 3 16)) rfl _))), ?_⟩
    simp [saveRead, srun, execB, upd, pick, h, sep]

#print axioms dispatch_isa
#print axioms retire

def main (args : List String) : IO Unit := do
  match Backend.X64.object "form_dispatch" (compile (gen dispatch)) with
  | .ok obj => IO.FS.writeBinFile args.head! obj
  | .error e => throw (IO.userError e)
