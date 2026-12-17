import FormLang.Architecture.ServiceResidentAdvanceRun

namespace FormLang.Architecture.ServiceResidentWitnessElf.Advance
open Backend.X64
open ServicePilotLiveDecode (bytes)
open ServicePilotWirePoll (Status)
open ServiceResidentWipe
open Sys.KResident (Entry)
open Packet (Code)
open Sys.KReady.Progress (Call Invocation maskFlag Fragment Round)
open Sys.Kernel (CUR)

theorem leaf {pc x ip y n} (h : XSteps Sys.KReady.X64.program pc x ip y n) :
    run n (.native pc x) = some (.native ip y) := by
  induction h with
  | refl => rfl
  | step hf hn _ ih => simp only [run, step, hf, hn, ih, bind, Option.bind]

theorem returned {site x y m c} (h : Scheduler.Returned site x y m c) :
    run (23+16*c.probes) (.native 0 (Scheduler.enter site x)) = some (resume (site.pc+5) y) := by
  obtain ⟨u,w,a,ra,rfl⟩ := h.path
  have addr : w.m.mem (w.r RSP) % 2^64 = site.pc+5 := by
    rw [a.slot] at ra ⊢
    rw [ra, Nat.mod_eq_of_lt]
    cases site <;> decide
  rw [show 23+16*c.probes = (22+16*c.probes)+1 by omega]
  refine join (leaf a.run) ?_
  rw [run, step, a.ret]
  change some (resume (w.m.mem (w.r RSP) % 2^64) (exec1 .ret w)) = _
  rw [addr]

theorem guard_run {n s t} (r : Gate.run n s = some t) :
    run n (.gate s) = some (.gate t) := by
  induction n generalizing s with
  | zero => rw [Gate.run] at r; cases r; rfl
  | succ n ih =>
    rw [Gate.run] at r
    rw [run, step]
    cases e : Gate.step s with
    | none => rw [e] at r; contradiction
    | some u => rw [e] at r; exact ih (s := u) r

#print axioms leaf
#print axioms returned
#print axioms guard_run

end FormLang.Architecture.ServiceResidentWitnessElf.Advance
